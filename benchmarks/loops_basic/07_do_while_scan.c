void clear_nonempty(int *a, int n) {
    if (n > 0) {
        int i = 0;
        do {
            a[i] = 0;
            i++;
        } while (i < n);
    }
}
