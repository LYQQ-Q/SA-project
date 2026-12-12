void bug_reverse_underflow(int *a, int n) {
    for (int i = n - 1; i >= -1; i--) {
        a[i] = 0;
    }
}
