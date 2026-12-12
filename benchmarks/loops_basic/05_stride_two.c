int pair_sum(int *a, int n) {
    int s = 0;
    for (int i = 0; i + 1 < n; i += 2) {
        s += a[i] + a[i + 1];
    }
    return s;
}
