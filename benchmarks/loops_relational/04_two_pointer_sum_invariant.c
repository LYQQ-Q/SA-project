void sum_invariant_check(void) {
    int a[10];
    int i = 0;
    int j = 10;
    while (i < 10) {
        a[i] = j;
        i++;
        j--;
    }
    assert(i + j == 10);
    assert(j == 0);
}
