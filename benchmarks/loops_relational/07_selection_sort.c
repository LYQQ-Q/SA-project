void selection_sort(int *a, int n) {
    for (int i = 0; i < n; i++) {
        int min_idx = i;
        for (int j = i + 1; j < n; j++) {
            if (a[j] < a[min_idx]) {
                min_idx = j;
            }
        }
        int t = a[i];
        a[i] = a[min_idx];
        a[min_idx] = t;
    }
}
