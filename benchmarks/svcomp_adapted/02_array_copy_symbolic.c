void svcomp_copy1(int *a, int *b, int n) {
    int i = 0;
    while (i < n) {
        b[i] = a[i];
        i++;
    }
    for (int x = 0; x < n; x++) {
        int v = b[x];
        a[x] = v;
    }
}
