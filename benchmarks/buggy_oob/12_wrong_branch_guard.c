int bug_or_guard(int *a, int n, int idx) {
    if (idx >= 0 || idx < n) {
        return a[idx];
    }
    return 0;
}
