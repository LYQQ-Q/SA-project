int vla_init(int n) {
    assume(n >= 1);
    int a[n];
    for (int i = 0; i < n; i++) {
        a[i] = i;
    }
    return a[n - 1];
}
