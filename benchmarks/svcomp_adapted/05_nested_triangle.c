int svcomp_triangle(int *a, int n) {
    int total = 0;
    for (int i = 0; i < n; i++) {
        for (int j = i; j < n; j++) {
            total += a[i] + a[j];
        }
    }
    return total;
}
