void svcomp_converge(void) {
    int a[20];
    int x = 0;
    int y = 20;
    while (x < y) {
        a[x] = 0;
        a[y - 1] = 1;
        x++;
        y--;
    }
    assert(x + y == 20);
    assert(x == 10);
}
