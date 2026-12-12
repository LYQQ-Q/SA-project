int post_loop_write(void) {
    int a[100];
    int i = 0;
    while (i < 50) {
        a[i] = i;
        i++;
    }
    a[i] = 999;
    return a[50];
}
