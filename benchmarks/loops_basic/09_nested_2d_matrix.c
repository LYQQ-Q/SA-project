int matrix_fill(void) {
    int m[8][8];
    for (int i = 0; i < 8; i++) {
        for (int j = 0; j < 8; j++) {
            m[i][j] = i + j;
        }
    }
    return m[7][7];
}
