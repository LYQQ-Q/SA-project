# OctaBound — 基于关系型抽象解释的 C 语言循环数组越界验证器

`OctaBound` 是《软件分析技术》课程个人项目：一个**纯 Python 标准库实现（零第三方依赖）**的 C 语言静态数组越界验证工具。

它在同一套控制流图与不动点引擎上，实现了三层数值抽象域：**Interval（区间域）**、**Zone（差分约束域）**与 **Octagon（八角形域，Miné 2006 整数强闭包）**。

引擎配合延迟加宽、阈值加宽、嵌套循环分边加宽与带后不动点自检的变窄，能够自动推导循环不变量，证明排序、二分查找、双指针、滑动窗口和对称反转中的数组访问安全，同时准确捕获 off-by-one 等常见越界缺陷。

详细理论推导、系统设计与实验分析见项目报告：**[REPORT.md](./REPORT.md)**。

---

## 环境要求

- Python 3.9 及以上（**零第三方依赖**，无需 `pip install`）
- 可选：`clang`（仅在运行动态 ASan/UBSan 交叉验证时需要；若无 `clang`，纯 Python 的 CFG 动态对拍仍可正常运行）

---

## 快速上手（一键复现）

```bash
# 1. 运行全部单元测试与动态 Soundness 交叉验证（20 项测试）
make test

# 2. 在 46 个 C 基准用例上运行 6 档抽象域与消融对比实验
make bench

# 3. 单独运行动态 Soundness 对拍（2760 次 CFG 具体执行 + 32 份 clang ASan 真机运行）
make soundness

# 4. 查看典型算法（插入排序、八角形耦合计数器、错误二分查找）的分析演示
make demo
```

也可以直接通过 CLI 分析任意单个 C 文件：

```bash
python3 -m octabound check benchmarks/loops_relational/06_insertion_sort.c --domain octagon --show-invariants
python3 -m octabound check benchmarks/loops_relational/14_coupled_counter_array.c --domain zone --show-invariants
python3 -m octabound check benchmarks/loops_relational/14_coupled_counter_array.c --domain octagon --show-invariants
python3 -m octabound check benchmarks/buggy_oob/09_bsearch_wrong_r.c --domain octagon --show-invariants
```

---

## 核心实验结果（46 个 C 基准用例）

基准集包含 34 个安全程序（32 个八角形可表达程序 + 2 个用于展示理论边界的 Polyhedra/非线性局限用例）与 12 个真实越界缺陷程序（含 SV-COMP 改编用例）：

| 配置 | 安全用例证明率 | 安全访问证明率 | 真越界检出率 | 确凿越界数 | 漏报数 (Unsound) | 总耗时 (ms) |
| --- | ---: | ---: | ---: | ---: | ---: | ---: |
| Interval | 5/34 (14.7%) | 21/90 (23.3%) | 12/12 (100.0%) | 2 | 0 | 61.5 |
| Zone | 27/34 (79.4%) | 84/90 (93.3%) | 12/12 (100.0%) | 2 | 0 | 106.3 |
| Octagon (base) | 27/34 (79.4%) | 83/90 (92.2%) | 12/12 (100.0%) | 2 | 0 | 129.6 |
| Octagon (+narrow) | 32/34 (94.1%) | 88/90 (97.8%) | 12/12 (100.0%) | 2 | 0 | 164.0 |
| Octagon (+thresh) | 32/34 (94.1%) | 88/90 (97.8%) | 12/12 (100.0%) | 2 | 0 | 172.3 |
| Octagon (+narrow+thresh) | 32/34 (94.1%) | 88/90 (97.8%) | 12/12 (100.0%) | 2 | 0 | 204.1 |

> 注：未证明的 2 个安全用例是 `benchmarks/limitations/` 里刻意保留的理论边界样例（`2*i < 2*n` 与 `i*i < n`），工具保守报 `WARNING` 以保证 Soundness。其余 **32/32 八角形可表达用例全部证出**，**12/12 越界用例零漏报**。

**三重 Soundness 验证实测结果**：
- 静态后不动点自检（$F(X) \sqsubseteq X$）：全部配置 × 全部 46 个用例 **100% 通过**。
- 动态 CFG 具体执行对拍：46 个函数 × 60 轮边界与随机输入 = **2,760 次执行、283,702 次节点不变量逐条校验，0 次违例**；12/12 个 `buggy_oob` 用例均在运行时复现真实越界。
- `clang -fsanitize=address,undefined` 真机交叉验证：全部 **32 份**被 Octagon 证为全安全的 C 函数经自动生成的 harness 编译运行，**0 次 ASan/UBSan 崩溃**。

---

## 目录结构

```text
.
├── README.md                  # 快速开始与结果概览
├── REPORT.md                  # 完整课程项目报告（数学原理、架构、实验与验证）
├── Makefile                   # 一键测试、基准对比、Soundness 验证与演示
├── octabound/
│   ├── cli.py                 # 命令行入口 (check / bench / verify-soundness / dump-cfg)
│   ├── frontend/
│   │   ├── lexer.py           # C 子集词法分析（支持整数 #define、//@ 注解）
│   │   ├── ast_nodes.py       # AST 节点定义
│   │   ├── expr_parser.py     # C 表达式解析器
│   │   ├── parser.py          # C 语句与函数解析器
│   │   └── cfg.py             # CFG 构造、循环头/回边标注、数组虚拟长度变量绑定
│   ├── domains/
│   │   ├── base.py            # 区间算术、LinearExpr 与 AbstractDomain 基类
│   │   ├── interval.py        # Interval 区间抽象域
│   │   ├── zone.py            # Zone 差分约束 DBM 抽象域
│   │   └── octagon.py         # Octagon 八角形抽象域（Miné 2006 整数紧化强闭包）
│   ├── analysis/
│   │   ├── engine.py          # RPO 混沌迭代、分边嵌套循环加宽、后不动点自检变窄
│   │   └── verifier.py        # 数组越界与断言验证（含 &&/|| 短路守卫检查）
│   └── validation/
│       ├── benchmark.py       # 6 档多域与消融评测脚本
│       └── soundness_fuzzer.py# CFG 具体执行对拍 + clang ASan 真机验证器
├── benchmarks/                # 46 个 C 测试基准与 manifest.json
│   ├── loops_basic/           # 10 个基础循环安全用例
│   ├── loops_relational/      # 16 个关系不变量与经典算法安全用例
│   ├── svcomp_adapted/        # 6 个改编自 SV-COMP 的安全用例
│   ├── buggy_oob/             # 12 个真实常见数组越界缺陷用例
│   └── limitations/           # 2 个超八角形理论边界样例（Polyhedra / 非线性）
└── tests/                     # 20 项标准库 unittest 单元与集成测试
```
