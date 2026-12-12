int fixed_fill(void) {
    int a[16];
    for (int i = 0; i < 16; i++) {
        a[i] = i;
    }
    return a[0] + a[15];
}
