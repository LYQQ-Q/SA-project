int bug_bsearch(int *a, int n, int key) {
    int l = 0;
    int r = n;
    while (l <= r) {
        int mid = l + (r - l) / 2;
        if (a[mid] == key) {
            return mid;
        } else if (a[mid] < key) {
            l = mid + 1;
        } else {
            r = mid - 1;
        }
    }
    return -1;
}
