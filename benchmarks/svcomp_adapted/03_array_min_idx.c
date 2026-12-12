int svcomp_min_in_array(int *a, int n) {
    if (n <= 0) {
        return 0;
    }
    int best = 0;
    for (int i = 1; i < n; i++) {
        if (a[i] < a[best]) {
            best = i;
        }
    }
    return a[best];
}
