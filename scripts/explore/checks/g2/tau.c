// tau(n): first j with 3^{k_j} < 2^j (accelerated map); sigma(n): first j with T^j n < n. Records of tau; check tau==sigma.
#include <stdio.h>
#include <stdlib.h>
#include <math.h>
#include <stdint.h>
typedef unsigned __int128 u128;
int main(int argc,char**argv){
  uint64_t N=strtoull(argv[1],0,10); double l3=log2(3.0); int best=0; long bad=0;
  for(uint64_t n=2;n<=N;n++){
    u128 v=n; int j=0,k=0,tau=-1,sig=-1;
    while(1){ if(v&1){v=(3*v+1)/2;k++;} else v/=2; j++;
      if(tau<0 && k*l3<j) tau=j;
      if(v<n){sig=j;break;} }
    if(tau!=sig) bad++;
    if(tau>best){best=tau; printf("m(L) for L in (prev,%d]: n=%llu tau=%d  tau/log2n=%.2f\n",tau,(unsigned long long)n,tau,tau/log2((double)n));}
  }
  printf("tau!=sigma count: %ld (n<=%llu)\n",bad,(unsigned long long)N);
}
