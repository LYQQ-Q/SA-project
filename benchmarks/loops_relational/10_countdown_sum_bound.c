int palindrome_sum(int *a, int n) {
    int s = 0;
    for (int l = 0, r = n - 1; l <= r; l++, r--) {
        s += a[l] + a[r];
    }
    return s;
}
