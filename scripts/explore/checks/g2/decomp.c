// For m<=x in S_B(x) (3x+1, classical map), classify: time T to first reach x^B; min value before reaching.
// Also sojourn: #{m<=x: orbit stays >= x^theta for >= C*log2 x steps}, C=1..8
#include <stdio.h>
#include <stdlib.h>
#include <math.h>
#include <stdint.h>
typedef unsigned __int128 u128;
int main(int argc,char**argv){
  int k=atoi(argv[1]); double B=atof(argv[2]), th=atof(argv[3]); uint64_t x=1ULL<<k;
  double tB=pow(2,B*k), tth=pow(2,th*k);
  long hist[64]={0}; long nS=0, viaLow=0; long soj[17]={0};
  for(uint64_t m=1;m<=x;m++){
    u128 v=m; long s=0; int low=0; long firstlow=-1;
    while(1){
      if((double)v>=tB){ nS++; long r=(long)(s/(double)k); if(r>63)r=63; hist[r]++; if(low) viaLow++; break;}
      if(v==1) break;
      if(!low && (double)v<tth){low=1; firstlow=s;}
      v=(v&1)?3*v+1:v>>1; s++;
    }
    long st = low? firstlow : s; // steps staying >= x^theta (until drop or end)
    if(!low && v==1) st=s;
    for(int C=1;C<=16;C++) if(st>=C*k) soj[C]++;
  }
  printf("k=%d B=%.2f th=%.2f |S|=%ld viaLow(drop below x^th before climbing)=%ld\n",k,B,th,nS,viaLow);
  printf("time-to-x^B in units of log2 x:"); for(int r=0;r<20;r++) printf(" %ld",hist[r]); printf("\n");
  printf("sojourn counts (stay>=x^th for >= C log2 x steps), C=1..16:"); for(int C=1;C<=16;C++) printf(" %ld",soj[C]); printf("\n");
}
