int find_value(int *a, int n, int target) {
    int i = 0;
    while (i < n && a[i] != target) {
        i++;
    }
    if (i < n) {
        return a[i];
    }
    return -1;
}
