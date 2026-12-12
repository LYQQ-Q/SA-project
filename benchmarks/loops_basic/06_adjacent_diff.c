void adjacent_diff(int *a, int *out, int n) {
    for (int i = 0; i < n - 1; i++) {
        out[i] = a[i + 1] - a[i];
    }
}
