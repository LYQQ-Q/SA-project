void coupled_reverse_write(void) {
    int a[20];
    int i = 0;
    int j = 19;
    while (i < 20) {
        a[j] = i;
        i++;
        j--;
    }
}
