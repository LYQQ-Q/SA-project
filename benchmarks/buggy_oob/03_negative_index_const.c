void bug_neg_const(int *a, int n) {
    if (n > 0) {
        a[-1] = 0;
    }
}
