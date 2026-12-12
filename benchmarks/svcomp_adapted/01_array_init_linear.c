#define SIZE 64
int svcomp_init1(void) {
    int a[SIZE];
    int i = 0;
    while (i < SIZE) {
        a[i] = 42;
        i++;
    }
    int s = 0;
    for (int x = 0; x < SIZE; x++) {
        s += a[x];
    }
    return s;
}
