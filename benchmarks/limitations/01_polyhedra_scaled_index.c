//@ requires m == 2 * n && n >= 0
void fill_even_slots(int *b, int m, int n) {
    for (int i = 0; i < n; i++) {
        b[2 * i] = i;
    }
}
