// cnt[v] = #{m<=X : v in orbit(m)} (classical map) for v<=V. Then Psi(v)=v*cnt[v]/X.
#include <stdio.h>
#include <stdlib.h>
#include <stdint.h>
int main(int argc,char**argv){
  int kX=atoi(argv[1]), kV=atoi(argv[2]); uint64_t X=1ULL<<kX, V=1ULL<<kV;
  uint32_t *cnt=calloc(V+1,4);
  for(uint64_t m=1;m<=X;m++){ unsigned __int128 v=m; while(1){ if(v<=V) cnt[(uint64_t)v]++; if(v==1)break; v=(v&1)?3*v+1:v>>1; } }
  FILE*f=fopen(argv[3],"wb"); fwrite(cnt,4,V+1,f); fclose(f);
}
