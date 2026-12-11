// g2-c4 (i): #{n<=X : max_{j<=log2 n} T^j n >= n^{1+delta}}, accelerated T.
#include <stdio.h>
#include <stdlib.h>
#include <math.h>
#include <stdint.h>
int main(int argc,char**argv){
  int K=atoi(argv[1]); double ds[]={0.05,0.1,0.15,0.2,0.3,0.4,0.5,0.6}; int nd=8;
  for(int k=14;k<=K;k+=2){ uint64_t X=1ULL<<k; printf("k=%d",k);
    for(int d=0;d<nd;d++){ uint64_t c=0;
      for(uint64_t n=2;n<=X;n++){ double ln=log2((double)n); int t=(int)ln; unsigned __int128 v=n; double thr=pow((double)n,1+ds[d]);
        for(int j=0;j<t;j++){ v=(v&1)?(3*v+1)/2:v/2; if((double)v>=thr){c++;break;} } }
      printf(" d%.2f:%.3f",ds[d], c? log2((double)c)/k : -1.0); }
    printf("\n"); fflush(stdout);}
}
