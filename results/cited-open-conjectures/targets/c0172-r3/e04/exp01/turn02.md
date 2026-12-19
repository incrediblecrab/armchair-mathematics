```python
from pathlib import Path
import pickle, struct, itertools, subprocess, time
import numpy as np
from collections import Counter

D = Path("/home/runner/work/_temp/w/spoke-sector-d1iimwm6")
with (D/"catalog.pickle").open("rb") as f:
    catalog = pickle.load(f)
patterns = []
for t in itertools.product(range(4), repeat=4):
    seq = [v for v in dict.fromkeys(t) if v]
    if seq == list(range(1, len(seq)+1)):
        patterns.append((t[0], t[1], 0, t[2], t[3]))
with (D/"patterns.txt").open("w") as f:
    for pat in patterns:
        print(*pat, file=f)
for n in range(6,12):
    with (D/f"g{n}.bin").open("wb") as f:
        for p in range(6,n+1):
            catalog[n,p].tofile(f)

# First projection of the joint table: can a single off-path-valid
# assignment supply color c at ALL five marked neighborhoods? If so it
# simulates the masks of a fan with tip color c (path edges remain present).
# Missing bits in this projection are not certificates of rejection.
src = r'''
#include <algorithm>
#include <array>
#include <cstdint>
#include <cstdio>
#include <cstdlib>
#include <vector>
using namespace std;
using W=uint64_t;
struct Bits { W w[64]; };
static Bits good[64][16][4], see[64][16][4];
int main(int argc,char**argv){
 int n=atoi(argv[1]),m=n-5,N=1<<(2*m),nw=(N+63)/64;
 FILE *f=fopen("patterns.txt","r"); vector<array<int,5>> pats; array<int,5> pa;
 while(fscanf(f,"%d%d%d%d%d",&pa[0],&pa[1],&pa[2],&pa[3],&pa[4])==5)pats.push_back(pa);
 fclose(f);
 for(int j=0;j<N;j++){
   int mask[64]={};
   for(int s=1;s<(1<<m);s++)mask[s]=mask[s&(s-1)]|1<<((j>>(2*__builtin_ctz(s)))&3);
   W bit=W(1)<<(j%64);
   for(int s=0;s<(1<<m);s++)for(int b=0;b<16;b++){
     int z=mask[s]|b;
     for(int d=0;d<=min(3,__builtin_popcount((unsigned)z));d++)good[s][b][d].w[j/64]|=bit;
     for(int c=0;c<4;c++)if(z>>c&1)see[s][b][c].w[j/64]|=bit;
   }
 }
 char tmp[64];sprintf(tmp,"g%d.bin",n);f=fopen(tmp,"rb");
 sprintf(tmp,"fan%d.bin",n);FILE *out=fopen(tmp,"wb");
 W g; while(fread(&g,8,1,f)){
   int adj[11]={},deg[11];
   for(int j=1;j<n;j++)for(int i=0;i<j;i++)if(g>>(j*(j-1)/2+i)&1){
      adj[j]|=1<<i;adj[i]|=1<<j;
   }
   for(int i=0;i<n;i++)deg[i]=min(3,__builtin_popcount((unsigned)adj[i]));
   unsigned char row[64];int ip=0;
   for(auto &P:pats){
     int bm[32]={};for(int s=1;s<32;s++)bm[s]=bm[s&(s-1)]|1<<P[__builtin_ctz(s)];
     const W *v[6],*q[4][5];
     for(int i=5;i<n;i++)v[i-5]=good[adj[i]>>5][bm[adj[i]&31]][deg[i]].w;
     for(int i=0;i<5;i++)for(int c=0;c<4;c++)q[c][i]=see[adj[i]>>5][bm[adj[i]&31]][c].w;
     unsigned char hits=0;
     for(int w=0;w<nw && hits!=15;w++){
       W ok=v[0][w];for(int i=1;i<m;i++)ok&=v[i][w];
       if(!ok)continue;
       for(int c=0;c<4;c++)if(!(hits>>c&1) &&
          (ok&q[c][0][w]&q[c][1][w]&q[c][2][w]&q[c][3][w]&q[c][4][w]))hits|=1<<c;
     }
     row[ip++]=hits;
   }
   fwrite(row,1,ip,out);
 }
 fclose(f);fclose(out);
}
'''
(D/"fan.cpp").write_text(src)
subprocess.run(["g++","-O3","-std=c++17","fan.cpp","-o","fan"],cwd=D,check=True)
ts=time.monotonic()
rows=[]
for n in range(6,12):
    subprocess.run(["./fan",str(n)],cwd=D,check=True)
    M=np.fromfile(D/f"fan{n}.bin",dtype=np.uint8).reshape(-1,len(patterns))
    assert len(M)==sum(len(catalog[n,p]) for p in range(6,n+1))
    rows.append(M)
    U=np.bitwise_and.reduce(np.concatenate(rows),axis=0)
    print("through order",n,"common fan records",sum(int(x).bit_count() for x in U),
          "elapsed",round(time.monotonic()-ts,2),flush=True)
M=np.concatenate(rows)
print("common records:",[(p,int(v)) for p,v in zip(patterns,U) if v])
print("distinct projected sector tables:",len(np.unique(M,axis=0)))
print("weakest individual tables (record count, multiplicity):",
      sorted(Counter(np.array([i.bit_count() for i in range(16)])[M].sum(axis=1)).items())[:12])
```
