void coupled_half_meet(void) {
    int a[32];
    int i = 0;
    int j = 31;
    while (i < 16) {
        a[i] = 1;
        a[j] = 2;
        i++;
        j--;
    }
    a[i] = 3;
    a[j] = 4;
}
