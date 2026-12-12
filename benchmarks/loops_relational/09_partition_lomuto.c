int lomuto_partition(int *a, int n) {
    if (n <= 0) {
        return 0;
    }
    int pivot = a[n - 1];
    int i = 0;
    for (int j = 0; j < n - 1; j++) {
        if (a[j] <= pivot) {
            int t = a[i];
            a[i] = a[j];
            a[j] = t;
            i++;
        }
    }
    int t2 = a[i];
    a[i] = a[n - 1];
    a[n - 1] = t2;
    return i;
}
