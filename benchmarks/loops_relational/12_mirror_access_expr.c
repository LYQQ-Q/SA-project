int mirror_dot(int *a, int n) {
    int s = 0;
    for (int i = 0; i < n; i++) {
        s += a[i] + a[n - 1 - i];
    }
    return s;
}
