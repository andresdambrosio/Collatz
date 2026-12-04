/* Ronda 17: todos los bloques paradójicos (Rozier–Terracol) de inicio n ≤ N, de cualquier largo.
 *
 * Mapa acelerado T(y) = y/2, (3y+1)/2. Un bloque (n, k) con j impares es paradójico si 3^j < 2^k y T^k(n) ≥ n.
 * Para cada n se sigue la órbita hasta llegar a 1 (o KMAX pasos) y se registra cada k paradójico, con el menor impar
 * del bloque (para chequear el sándwich: algún impar del bloque es ≤ C_{jk} = 1/(3(2^{δ/j}-1)), δ = k - j log2 3).
 *
 * También calcula B(Y) = máximo de la órbita de los y ≤ Y (para decidir hasta qué C_{jk} la lista es completa:
 * si C_{jk} ≤ Y y B(Y) ≤ N, todo paradójico de tipo (j,k) tiene n ≤ T^k(n) ≤ B(Y) ≤ N).
 *
 * Uso: cc -O2 -o /tmp/pa scripts/paradoxical_all.c -lm && ./pa N   (salida: una línea por bloque paradójico)
 */
#include <stdio.h>
#include <stdlib.h>
#include <math.h>
#include <stdint.h>

#define KMAX 4000

int main(int argc, char **argv) {
    uint64_t N = argc > 1 ? strtoull(argv[1], 0, 10) : 1000000;
    const long double L3 = 1.58496250072115618145373894394781651L;
    uint64_t Bmax = 0, Brec_y = 0;
    long blocks = 0, viol = 0;
    for (uint64_t n = 1; n <= N; n++) {
        uint64_t y = n, ymin_odd = UINT64_MAX, mx = n;
        int a = 0;
        for (int k = 1; k <= KMAX; k++) {
            if (y & 1) { if (y < ymin_odd) ymin_odd = y; y = (3 * y + 1) / 2; a++; }
            else y /= 2;
            if (y > mx) mx = y;
            if (y >= n && n > 2) {
                long double delta = (long double)k - a * L3;
                if (delta > 0) {
                    /* sándwich: C = 1/(3(2^{δ/a}-1)) */
                    long double C = 1.0L / (3.0L * (powl(2.0L, delta / a) - 1.0L));
                    int ok = (long double)ymin_odd <= C * (1 + 1e-12L);
                    if (!ok) viol++;
                    printf("%d %d %llu %llu %.6Lf %.3Lf %llu\n", a, k, (unsigned long long)n,
                           (unsigned long long)y, delta, C, (unsigned long long)ymin_odd);
                    blocks++;
                }
            }
            if (y == 1) break;
            if (y > (UINT64_MAX - 1) / 3) { fprintf(stderr, "overflow n=%llu\n", (unsigned long long)n); return 1; }
        }
        if (mx > Bmax) { Bmax = mx; Brec_y = n; fprintf(stderr, "B: y=%llu max=%llu\n", (unsigned long long)n, (unsigned long long)mx); }
    }
    fprintf(stderr, "N=%llu bloques=%ld violaciones_sandwich=%ld\n", (unsigned long long)N, blocks, viol);
    return 0;
}
