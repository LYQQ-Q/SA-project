void reverse_inplace(int *a, int n) {
    int l = 0;
    int r = n - 1;
    while (l < r) {
        int tmp = a[l];
        a[l] = a[r];
        a[r] = tmp;
        l++;
        r--;
    }
}
