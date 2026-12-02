/* Ronda 13: máxima fracción de pasos impares en la ventana [L, L+W) para todos los n impares de L cifras.
   k = 3: C_3 (acarreos de vida <= 3); k = 0 en la línea de comandos = Collatz (control).
   Uso: c3_window k L W   (unsigned __int128; aborta si el número pasa de 120 bits)
   Imprime: máximo de impares en la ventana, cuántos n lo alcanzan, un testigo, y el histograma de la cola. */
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
static int bits(u128 n) { int l = 0; while (n) { l++; n >>= 1; } return l; }
int main(int argc, char **argv) {
  K = atoi(argv[1]); int L = atoi(argv[2]); int W = atoi(argv[3]);
  long hist[1024] = {0}; int best = -1; unsigned long long wit = 0; long nbest = 0;
  for (unsigned long long n0 = (1ULL << (L - 1)) | 1; n0 < (1ULL << L); n0 += 2) {
    u128 n = n0; int odd = 0;
    for (int t = 0; t < L + W; t++) {
      if (t >= L && (n & 1)) odd++;
      n = step(n);
      if (bits(n) > 120) { printf("overflow\n"); return 1; }
    }
    hist[odd]++;
    if (odd > best) { best = odd; wit = n0; nbest = 1; } else if (odd == best) nbest++;
  }
  printf("k=%d L=%d W=%d  max_impares=%d (%.4f)  n_max=%ld  testigo=%llu\n", K, L, W, best, (double)best / W, nbest, wit);
  printf("cola:"); for (int o = best; o >= 0 && o > best - 8; o--) printf(" %d:%ld", o, hist[o]); printf("\n");
  return 0;
}
