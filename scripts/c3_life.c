/* Ronda 13: vida máxima de las órbitas de n impar con L cifras: pasos hasta llegar a <= 2 (C_3: ciclos {1,2} y {0};
   Collatz: tiempo total de parada). También la máxima fracción de impares durante la vida (sólo vidas >= 2L).
   Uso: c3_life k Lmin Lmax  (k = 0 es Collatz). */
#include <stdio.h>
#include <stdlib.h>
typedef unsigned __int128 u128;
static int K;
static inline u128 step(u128 n) {
  if (!(n & 1)) return n >> 1;
  u128 a = n, b = n << 1;
  if (K == 0) return (a + b + 1) >> 1;
  u128 G = a & b, P = a ^ b, c = (G << 1) | 1, tot = c;
  for (int j = 1; j < K; j++) { c = (P & c) << 1; tot |= c; }
  return (P ^ tot) >> 1;
}
int main(int argc, char **argv) {
  K = atoi(argv[1]); int L0 = atoi(argv[2]), L1 = atoi(argv[3]);
  for (int L = L0; L <= L1; L++) {
    long best = 0; unsigned long long wit = 0; double dmax = 0; unsigned long long dwit = 0; long stuck = 0;
    for (unsigned long long n0 = (1ULL << (L - 1)) | 1; n0 < (1ULL << L); n0 += 2) {
      u128 n = n0; long t = 0, odd = 0;
      while (n > 2 && t < 100000) { if (n & 1) odd++; n = step(n); t++; }
      if (t >= 100000) { stuck++; continue; }
      if (t > best) { best = t; wit = n0; }
      if (t >= 2 * L && (double)odd / t > dmax) { dmax = (double)odd / t; dwit = n0; }
    }
    printf("k=%d L=%2d  vida_max=%5ld (%.2f L)  testigo=%llu  max_frac_impares(vida>=2L)=%.4f [%llu]  sin_terminar=%ld\n",
           K, L, best, (double)best / L, wit, dmax, dwit, stuck);
    fflush(stdout);
  }
  return 0;
}
