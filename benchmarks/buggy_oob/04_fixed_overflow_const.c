int bug_fixed_overflow(void) {
    int a[10];
    a[10] = 42;
    return a[0];
}
