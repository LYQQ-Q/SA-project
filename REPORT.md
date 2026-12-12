# OctaBound 项目报告：基于关系型抽象解释的 C 语言循环数组越界验证器

## 1. 背景与目标

数组越界（Out-of-Bounds, OOB）是 C 语言中最常见、也最危险的内存安全漏洞之一。用静态分析在编译期证明循环中的数组读写安全，长期面临精度与成本的两难：

- **非关系型区间分析（Interval）** 只为每个变量独立维护 $[l, u]$，无法表达变量之间的大小关系。只要数组长度 `n` 是未知参数，连最普通的 `for (int i = 0; i < n; i++) a[i] = 0;` 都会因为不知道 `i < n` 而误报越界。
- **差分约束域（Zone）** 能记住 `x - y <= c`，解决了大多数单向遍历与差值比较问题，但表达不了变量和约束 `x + y <= c`。一旦遇到双指针收敛或耦合倒序计数器（如 `i + j == 19`，循环条件只写了 `i < 20`），Zone 在加宽后就会把 `j` 放宽到 $-\infty$，对完全安全的 `a[j]` 报出误报。

本项目实现了一个面向 C 子集的静态数组越界验证器 **OctaBound**，将课程中的**数据流与不动点求解、Widening/Narrowing、以及关系型抽象域（Zone / Octagon）** 完整落地为一个独立、零第三方依赖、可一键验证的命令行工具，并着重回答两个核心问题：

1. **精度提升是否真实可量化？** 通过在同一框架下对比 `Interval`、`Zone` 与四组 `Octagon` 消融配置，直观量化关系型抽象域、变窄与阈值加宽各自带来的收益。
2. **分析结果是否可靠（Sound）？** 不只靠静态手算，而是通过“静态后不动点自检 + 具体执行轨迹逐点核验 + `clang` ASan/UBSan 真机交叉运行”三层机制，验证工具既不把真越界错证为安全，也不输出违背运行时状态的假不变量。

---

## 2. 理论设计与关键算法

### 2.1 三层数值抽象域

OctaBound 通过统一的 `AbstractDomain` 接口（`octabound/domains/base.py`）支持三层精度递增的抽象域，便于公平对照：

1. **IntervalDomain（区间域，`interval.py`）**
   - 抽象状态为每个变量 $v$ 维护闭区间 $[l_v, u_v] \subseteq \mathbb{Z} \cup \{-\infty, +\infty\}$。
   - 算术运算严格对齐 C99 语义（例如整数除法向零截断 `c_div(-7, 2) == -3`，并显式处理 $0 \times \pm\infty = 0$）。
   - 条件精化支持对任意线性不等式 $\sum c_i v_i + k \le 0$ 做双向区间投影。

2. **ZoneDomain（差分约束域 / DBM，`zone.py`）**
   - 引入特殊零基准变量 $v_0 \equiv 0$，以 $(n+1) \times (n+1)$ 矩阵 $M$ 表示约束集合：
     $$M[i][j] = c \iff v_j - v_i \le c$$
     其中一元上界为 $v_j \le M[0][j]$，一元下界为 $v_i \ge -M[i][0]$。
   - 闭包采用 Floyd-Warshall 最短路算法；若存在 $M[i][i] < 0$ 则存在负环，状态立即化为 $\bot$（不可达）。

3. **OctagonDomain（八角形域，`octagon.py`）**
   - 依据 Miné (2006) 与 Bagnara–Hill–Zaffanella (2008)，将每个程序变量 $v_k$ 拆成两个带符号形式变量 $x_{2k} = +v_k$ 与 $x_{2k+1} = -v_k$（记取反 $\bar{i} = i \oplus 1$），用 $2n \times 2n$ 矩阵统一表示所有形如 $\pm v_a \pm v_b \le c$ 和 $\pm v_a \le c$ 的约束：
     - $v_b - v_a \le c \iff M[2a][2b] \le c \;\land\; M[2b+1][2a+1] \le c$
     - $v_a + v_b \le c \iff M[2a+1][2b] \le c \;\land\; M[2b+1][2a] \le c$
     - $-v_a - v_b \le c \iff M[2a][2b+1] \le c \;\land\; M[2b][2a+1] \le c$
     - $v_a \le c \iff M[2a+1][2a] \le 2c$，$v_a \ge c \iff M[2a][2a+1] \le -2c$
   - **整数紧化强闭包（Integer Tight Closure）** 分四步完成规范化：
     1. **相干化（Coherence）**：$M[i][j] \leftarrow \min(M[i][j], M[\bar{j}][\bar{i}])$；
     2. **最短路（Floyd-Warshall）**：传递闭合所有差/和约束并检测负环；
     3. **整数偶数紧化（Tightening）**：因 $x_{\bar{i}} - x_i = \pm 2v \in 2\mathbb{Z}$ 必为偶数，故将 $M[i][\bar{i}]$ 向下收紧至 $2 \lfloor M[i][\bar{i}] / 2 \rfloor$，再检查 $M[i][\bar{i}] + M[\bar{i}][i] < 0$；
     4. **强闭包（Strengthening）**：$M[i][j] \leftarrow \min\left(M[i][j], \frac{M[i][\bar{i}] + M[\bar{j}][j]}{2}\right)$，把一元界合成为二元界。

### 2.2 精确且 Sound 的抽象转移函数

- **可逆仿射赋值精确更新**：
  - 对 `x = x + c` 与 `x = -x + c`（Octagon 交换 $2k \leftrightarrow 2k+1$ 行列后平移），无需 `forget(x)`，直接原地变换矩阵，完整保留 `x` 与其他变量的全部和差关系（如双指针同步更新 `l++; r--;` 完整保持 `l + r == n - 1`）。
- **多变量线性赋值的代数消元投影**：
  - 对 `j = n - 1 - i` 这类三元仿射赋值，在 `forget(j)` 之前，利用当前闭矩阵逐个计算 $e - y$、$y - e$、$e + y$、$-e - y$ 的 Sound 上界。当表达式与变量 $y$ 代数抵消后（例如 $(n - 1 - i) - n = -1 - i \le -1$），可直接投影出 `j <= n - 1` 和 `j >= 0`。
- **二分中点 Sound 推导规则**：
  - 识别 `(l + r) / 2` 与 `l + (r - l) / 2`（含右移 `>> 1`）。仅当当前抽象状态已经能证明 $0 \le l \le r$ 时，才引入合法不等式 $l \le \text{mid} \le r$（若已知 $l < r$ 则收紧为 $\text{mid} \le r - 1$）；前提不满足时自动退回通用区间求值，确保绝不失真。
- **非仿射操作安全退化**：
  - 遇到乘法 `i * i`、未知函数调用、数组元素读取等无法线性精确表达的操作时，退化为区间界或 $\top$，牺牲局部精度但守住 Soundness。

### 2.3 不动点求解：防震荡 Widening、嵌套循环分边加宽与自检 Narrowing

在 `octabound/analysis/engine.py` 中，不动点引擎针对抽象解释实践中最容易踩的三个坑做了专门处理：

1. **避免 DBM 加宽后重闭化导致不收敛（Miné 2006 §4.4）**
   若对 Widening 的结果立即做闭包并覆写回下一轮的左操作数，闭包重新引入的隐含边可能与加宽交互产生无限上升链。引擎为每个循环头单独保存**未重闭化的 `widen_raw[h]`** 推进加宽，仅把 `widen_raw[h].close()` 传递给循环体，保证每条矩阵边只能有限次跃迁至阈值或 $+\infty$，数学上必停机。
2. **嵌套循环分边加宽（避免外层更新诱发内层过早加宽）**
   在开发调试二维矩阵样例 `09_nested_2d_matrix.c` 时，实测发现若将循环头的全部入边混在一起加宽，外层循环头从 `i ∈ [0, 1]` 推进到 `i ∈ [0, 7]` 时，内层循环头会误把外层传进来的 `i <= 7` 当成内层发散变量加宽成 `i <= +inf`。
   引擎将循环头入边拆分为**非回边（外层入口 `entry_in`）**与**回边（循环体内部 `back_in`）**：外层入口更新采用精确 `join` 吸收，仅对回边超出当前基线的变化执行 `widen`。修复后，哪怕同时关闭 Narrowing 和 Thresholds，二维嵌套循环中内层仍能精确保持 `i ∈ [0, 7]`。
3. **带后不动点自检的 Narrowing**
   上升阶段收敛后执行最多 $K=2$ 轮下降 Narrowing 以收紧循环边界（例如从 `i ∈ [0, +inf]` 收紧回 `i ∈ [0, 50]`）。每轮结束后引擎会遍历 CFG 所有边检查是否仍满足后不动点条件 $F(X) \sqsubseteq X$；若任何非单调近似导致条件被破坏，立即回滚到上一轮合法后不动点。

---

## 3. 系统架构与工程实现

整个工具采用纯 Python 3.9+ 标准库编写，分为四层：

```text
C 源码 (.c)
  │
  ▼  [octabound/frontend]
Lexer (整数 #define / //@ 注解) ──► Recursive-Descent Parser ──► CFG Builder
  │   (标注 LOOP_HEADER & 回边、拆解 i++/三元式/逗号式、绑定数组长度变量 __len_a)
  ▼  [octabound/analysis/engine.py]
Fixpoint Engine (RPO 混沌迭代 + Delayed/Threshold Widening + Verified Narrowing)
  │   ◄──► 可切换抽象域 [IntervalDomain | ZoneDomain | OctagonDomain]
  ▼  [octabound/analysis/verifier.py]
Bounds & Assert Verifier (按 C 的 && / || 短路求值顺序逐点验证 0 ≤ idx < len(a))
  │
  ▼  [octabound/validation]
6 档 Benchmark 对比框架  &  动态 Soundness 对拍器 (CFG 具体执行 + clang ASan)
```

几个关键工程设计：

- **数组虚拟长度变量**：为每个局部固定数组 `int a[N]`、二维数组 `int m[R][C]`、变长数组 `int a[n]` 自动生成隐藏非负长度变量 `__len_a`（多维为 `__len_a_1`）。对无尺寸指针参数（如 `int *a, int n`），优先采用显式注解 `//@ length(a) == n`，其次按 C 惯例绑定相邻或共享的长度参数（`n/len/size` 等），并在 CLI 输出中显式打印 `assumed: len(a)==n`，不隐藏前提假设。
- **尊重 C 短路求值**：验证 `while (j >= 0 && a[j] > key)` 或 `if (i >= 0 && i < n && a[i] > 0)` 时，先用左侧条件精化抽象状态，再在精化后的状态上检查右侧的 `a[j]`/`a[i]`。这使得插入排序与哨兵查找均可直接证为安全。
- **三态精准判定**：每个数组访问点输出 `SAFE`（上下界均证明）、`DEFINITE_OOB`（证明必定 `< 0` 或 `>= len(a)`）、`WARNING`（未能证明，并给出缺失的上下界与当前区间）或 `UNREACHABLE`（不可达死代码）。

---

## 4. 实验评估与消融分析

### 4.1 基准测试集设计（共 46 个 C 程序，90 处安全访问 + 12 个缺陷函数）

| 类别 | 用例数 | 预期 | 涵盖场景 |
| --- | ---: | --- | --- |
| `loops_basic` | 10 | SAFE | 固定数组、参数长度遍历、双数组拷贝、前缀和、步长 2、相邻差、`do-while`、VLA、二维矩阵、`&&` 短路查找 |
| `loops_relational` | 16 | SAFE | 倒序遍历、`j = n - 1 - i` 对称拷贝、首尾双指针翻转、八角形和不变式 `i+j==10`、二分查找、插入排序、选择排序、滑动窗口、Lomuto 分区、循环后符号/步长访问、耦合计数器 `a[j]` 等 |
| `svcomp_adapted` | 6 | SAFE | 改编自 SV-COMP `ReachSafety-Arrays/Loops`（两阶段初始化、符号拷贝、`minInArray`、镜像和、上三角嵌套循环、双向收敛） |
| `buggy_oob` | 12 | OOB | `i <= n` 经典 off-by-one、未判空读 `a[0]`、`a[-1]`、`a[10]`、倒序忘减 1、倒序下溢 `i >= -1`、前缀和从 0 起、步长 2 漏守卫、二分错设 `r = n`、双指针错设 `r = n`、未校验参数下标、`&&` 误写为 `||` |
| `limitations` | 2 | SAFE（超域） | 需要一般 Polyhedra 的 `b[2*i]`（`m == 2*n`）与非线性二次下标 `a[i*i]`，用于诚实检验抽象域理论边界 |

### 4.2 6 档完整实验数据（一键复现：`make bench`）

| 配置 | 安全用例证明率 | 安全访问证明率 | 真越界检出率 | 确凿越界数 | 漏报数 (Unsound) | 总耗时 (ms) |
| --- | ---: | ---: | ---: | ---: | ---: | ---: |
| Interval | 5/34 (14.7%) | 21/90 (23.3%) | 12/12 (100.0%) | 2 | 0 | 61.5 |
| Zone | 27/34 (79.4%) | 84/90 (93.3%) | 12/12 (100.0%) | 2 | 0 | 106.3 |
| Octagon (base) | 27/34 (79.4%) | 83/90 (92.2%) | 12/12 (100.0%) | 2 | 0 | 129.6 |
| Octagon (+narrow) | 32/34 (94.1%) | 88/90 (97.8%) | 12/12 (100.0%) | 2 | 0 | 164.0 |
| Octagon (+thresh) | 32/34 (94.1%) | 88/90 (97.8%) | 12/12 (100.0%) | 2 | 0 | 172.3 |
| Octagon (+narrow+thresh) | 32/34 (94.1%) | 88/90 (97.8%) | 12/12 (100.0%) | 2 | 0 | 204.1 |

### 4.3 结论解读与典型案例

1. **Interval → Zone 跃升最显著（14.7% → 79.4%）**：Interval 只能处理常量长度数组（如 `int a[16]`），对所有参数长度数组全部失灵；Zone 引入差值约束 `i - len(a) <= -1` 后，一举攻克绝大多数单向、倒序与嵌套循环算法。
2. **Zone → Octagon 攻克和不变式死角（79.4% → 94.1%）**：在 5 个存在互补计数器的用例（`rel_octagon_sum_invariant`、`svcomp_octagon_mirror`、`svcomp_two_way_converge`、`rel_coupled_counter_oob`、`rel_coupled_half_meet`）上，Zone 全部误报，而 Octagon 全部证明。以 `14_coupled_counter_array.c`（`int a[20]; i=0; j=19; while (i < 20) { a[j] = i; i++; j--; }`）为例：
   - **Zone 推出**：`i ∈ [0, 20], j ∈ [-inf, 19]` → 无法证明 `0 <= j`，报 `WARNING`；
   - **Octagon 推出**：`i ∈ [0, 20], j ∈ [-1, 19], i + j ≤ 19, i + j ≥ 19` → 结合循环体守卫 `i <= 19` 推出 `j >= 0`，证出 `a[j]` **SAFE**。
3. **Widening 之后必须配合 Narrowing 或 Thresholds（79.4% → 94.1%）**：纯 `Octagon (base)` 在循环退出后继续访问数组（如 `11_bounded_threshold_loop.c`、`15_coupled_half_meet.c`、`16_stride_post_loop.c`）或校验退出后等式断言时，因加宽丢失上界而失败；开启 Narrowing 或 Thresholds 后全部恢复精准证明。
4. **开销极低**：尽管 Octagon 单次闭包为 $O(n^3)$，但由于单个 C 函数内活跃标量变量通常在 3–10 个，全套 46 个程序在纯 Python 下总分析耗时仅 **204 ms**（平均约 4.4 ms/文件）。
5. **复杂真实算法实测**：对经典插入排序 `06_insertion_sort.c`，Octagon 自动推导出内层循环不变量 `j ∈ [-1, +inf], i - n ≤ -1, j - n ≤ -2, j - i ≤ -1`，将 5 处数组读写（含短路守卫 `j >= 0 && a[j] > key` 和退出后 `a[j + 1] = key`）全部证明为 `SAFE`；对把右边界误设为 `r = n` 的错误二分查找 `09_bsearch_wrong_r.c`，工具推导出 `r - len(a) ≤ 0`（而非 `≤ -1`），准确报警。

---

## 5. 正确性与 Soundness 三重验证

为了避免“分析器自己写错了却给出虚假 SAFE”的隐患，项目建立了三层自动化验证（复现：`make all`）：

1. **抽象域数学公理单元测试（`tests/test_domains.py`, `test_parser_cfg.py`, `test_analyzer.py`，共 20 项）**
   - 验证偏序 `leq`、Join 上界性、C99 除法截断、Zone 负环检测、Octagon 整数偶数紧化（`2x <= 5 => x <= 2` 与整数无解判 $\bot$）、原地取反/平移、`j = n - 1 - i` 投影、以及无重闭化 Widening 有限步收敛性。
2. **静态后不动点全边自检（`engine.py::_is_valid_postfixpoint`）**
   - 每次分析结束都自动校验 CFG 上每条边是否满足 $\text{post}(X[u], e) \sqsubseteq X[v]$。全部 6 档配置 × 46 个文件 **100% 通过**。
3. **动态执行对拍 + `clang` ASan/UBSan 真机交叉验证（`octabound/validation/soundness_fuzzer.py`）**
   - **CFG 具体执行逐点校验**：对全部 46 个文件各生成 60 组边界值（`0, 1, 2, 3, 5, 8, 12`）与随机输入，在 CFG 上逐步精确执行，**每到达任意节点都调用 `state.check_concrete_point(env)` 核对真实变量值是否满足该点所有静态推导的区间与八角形不等式**。实测共完成 **2,760 次具体执行、283,702 次节点不变量检查，0 次违例**；同时确认 12/12 个 `buggy_oob` 缺陷用例均能在具体执行中触发真实越界。
   - **真实 C 编译器 ASan 验证**：对 Octagon 判定为全安全的全部 **32 个函数**，自动生成带 `calloc` 动态分配的 C driver，调用系统 `clang -O1 -fsanitize=address,undefined -fno-sanitize-recover=all` 编译运行，**32/32 编译通过且 0 次 ASan/UBSan 越界或未定义行为崩溃**。

---

## 6. 边界假设、局限性与后续展望

为保证分析结论透明，明确列出当前版本的适用边界：

1. **数学整数语义**：抽象域建立在无界数学整数 $\mathbb{Z}$ 上（与 Miné 2006 经典模型一致），未对 32 位补码回绕溢出（如 `INT_MAX + 1`）建模。
2. **单函数过程内分析**：当前聚焦单函数内循环与分支不变量推导，未实现跨函数过程间摘要；遇到未建模的外部函数调用时保守返回 $\top$。
3. **数组内容与指针别名**：追踪数组各维度长度而非数组内部存储元素值（元素读取抽象为 $\top$），且不支持复杂指针算术（如 `p++`）和结构体成员别名分析。
4. **抽象域表达力上限**：正如 `benchmarks/limitations/` 中两个用例所示，Octagon 无法表达系数非 $\pm 1$ 的一般线性关系（如 `2*i < 2*n`，需 Polyhedra 域）或非线性关系（如 `i*i < n`），对此类安全代码工具会保守报 `WARNING` 而绝不漏报。

**后续可扩展方向**：
- 对 Octagon 报 `WARNING` 的少量可疑点，按需接入 SMT 求解器（如 Z3）沿反向切片尝试构造具体越界反例，进一步区分真 Bug 与抽象域精度不足导致的误报；
- 扩展函数前置/后置条件摘要以支持跨函数过程间数组边界验证；
- 引入位宽敏感的机器整数回绕语义，处理接近 `INT_MAX` 时的溢出越界（如 `(l + r) / 2` 溢出）。

---

## 参考文献

1. P. Cousot, R. Cousot. *Abstract Interpretation: A Unified Lattice Model for Static Analysis of Programs by Construction or Approximation of Fixpoints*. POPL 1977.
2. F. Bourdoncle. *Efficient Chaotic Iteration Strategies with Widenings*. FMPA 1993.
3. A. Miné. *The Octagon Abstract Domain*. Higher-Order and Symbolic Computation, 19(1):31–100, 2006.
4. R. Bagnara, P. M. Hill, E. Zaffanella. *Weakly-Relational Shapes for Numeric Abstractions: Improved Algorithms and Proofs of Correctness*. Formal Methods in System Design, 35(3):279–323, 2009.
