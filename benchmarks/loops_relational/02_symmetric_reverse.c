void reverse_copy(int *a, int *b, int n) {
    for (int i = 0; i < n; i++) {
        int j = n - 1 - i;
        b[j] = a[i];
    }
}
