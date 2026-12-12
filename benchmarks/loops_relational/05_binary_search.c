int binary_search(int *a, int n, int key) {
    int l = 0;
    int r = n - 1;
    while (l <= r) {
        int mid = l + (r - l) / 2;
        int v = a[mid];
        if (v == key) {
            return mid;
        } else if (v < key) {
            l = mid + 1;
        } else {
            r = mid - 1;
        }
    }
    return -1;
}
