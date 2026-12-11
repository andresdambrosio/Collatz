#include <stdio.h>
#include <math.h>
#include <stdlib.h>
typedef unsigned __int128 u128;
int main(int argc,char**argv){
  int K=atoi(argv[1]); double B=atof(argv[2]);
  unsigned long x=1UL<<K; double lim=pow((double)x,B); long cnt=0;
  for(unsigned long m=1;m<=x;m++){
    u128 n=m; double mx=(double)m;
    while(n!=1){ n = (n&1)? 3*n+1 : n>>1; double d=(double)n; if(d>mx){mx=d; if(mx>=lim) break;} }
    if(mx>=lim) cnt++;
  }
  printf("K=%d B=%.2f #S=%ld exp=%.3f\n",K,B,cnt,log((double)cnt)/log((double)x));
}
