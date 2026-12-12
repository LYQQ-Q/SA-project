#define N 20
void svcomp_mirror_sum(void) {
    int a[N];
    int i = 0;
    int j = N;
    while (i < N) {
        a[i] = 1;
        a[j - 1] = 2;
        i++;
        j--;
    }
    assert(i + j == N);
}
