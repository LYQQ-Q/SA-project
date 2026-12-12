void post_loop_last_elem(int *a, int n) {
    if (n > 0) {
        int i = 0;
        while (i < n) {
            a[i] = i;
            i++;
        }
        a[i - 1] = 0;
    }
}
