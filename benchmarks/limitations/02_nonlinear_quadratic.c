void write_squares(int *a, int n) {
    for (int i = 0; i * i < n; i++) {
        a[i * i] = i;
    }
}
