void bug_two_pointer(int *a, int n) {
    int l = 0;
    int r = n;
    while (l < r) {
        int t = a[l];
        a[l] = a[r];
        a[r] = t;
        l++;
        r--;
    }
}
