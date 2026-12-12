//@ requires k >= 1 && k <= n
int sliding_window(int *a, int n, int k) {
    int sum = 0;
    for (int i = 0; i < k; i++) {
        sum += a[i];
    }
    int best = sum;
    int l = 0;
    for (int r = k; r < n; r++) {
        sum = sum + a[r] - a[l];
        l++;
        if (sum > best) {
            best = sum;
        }
    }
    return best;
}
