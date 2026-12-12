int stride_post_loop(void) {
    int a[50];
    int i = 0;
    while (i < 40) {
        a[i] = i;
        i += 2;
    }
    a[i] = 99;
    return a[i];
}
