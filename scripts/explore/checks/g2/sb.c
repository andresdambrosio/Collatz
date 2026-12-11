// S_B(x) = #{m<=x : max orbit(m) >= x^B}, classical map n->n/2, 3n+d.
// mode 1: 3x+1 (memo max), mode -1: 3x-1 (memo max, cycles), mode 5: 5x+1 (simulate with cap)
#include <stdio.h>
#include <stdlib.h>
#include <math.h>
#include <stdint.h>
typedef unsigned __int128 u128;
int main(int argc,char**argv){
  int mode=atoi(argv[1]); int K=atoi(argv[2]); uint64_t N=1ULL<<K;
  double Bs[]={1.1,1.2,1.3,1.5,1.8,2.0}; int nB=6;
  if(mode==1||mode==-1){
    double *lm=malloc(sizeof(double)*(N+1)); // log2 of orbit max
    lm[1]=(mode==1)?2.0:log2(2.0); // 3x+1: 1->4->2->1 max 4 ; 3x-1: 1->2->1 max 2
    for(uint64_t m=2;m<=N;m++){
      u128 v=m, mx=m; 
      for(long s=0;;s++){
        if(v&1) v = (mode==1)? 3*v+1 : 3*v-1; else v>>=1;
        if(v>mx) mx=v;
        if(v<m || v==m) break;
        if(s>100000000){fprintf(stderr,"long %llu\n",(unsigned long long)m);exit(1);}
      }
      double l=log2((double)mx);
      if(v<m && lm[v]>l) l=lm[v];
      lm[m]=l;
    }
    for(int k=10;k<=K;k++){ uint64_t x=1ULL<<k; printf("%d",k);
      for(int b=0;b<nB;b++){ double t=Bs[b]*k; uint64_t c=0; for(uint64_t m=1;m<=x;m++) if(lm[m]>=t) c++; printf(" %llu",(unsigned long long)c);} printf("\n");}
  } else {
    // 5x+1: for each x, B: count m<=x whose orbit reaches x^B before entering a cycle
    for(int k=10;k<=K;k++){ uint64_t x=1ULL<<k; printf("%d",k);
      for(int b=0;b<nB;b++){ double t=pow(2.0,Bs[b]*k); uint64_t c=0;
        for(uint64_t m=1;m<=x;m++){ u128 v=m; int hit=0; long s;
          for(s=0;s<100000;s++){ if((double)v>=t){hit=1;break;}
            if(v==1||v==13||v==17) break; // cycle members (1-cycle {1,6,3,16,8,4,2}, 13, 17 cycles)
            if(v&1) v=5*v+1; else v>>=1; }
          if(s==100000) hit=1; // treat as escaping
          c+=hit; }
        printf(" %llu",(unsigned long long)c);} printf("\n"); fflush(stdout);}
  }
}
