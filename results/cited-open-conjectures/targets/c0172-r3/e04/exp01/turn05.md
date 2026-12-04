```python
from array import array
from functools import cache
from pathlib import Path
from tempfile import TemporaryDirectory
import itertools, subprocess, time
import numpy as np

def edge(i,j):
    if i>j: i,j=j,i
    return 1<<(j*(j-1)//2+i)
def trans(gs,I):
    if I==list(range(len(I))): return gs
    bits=[edge(I[i],I[j]) for j in range(len(I)) for i in range(j)]
    tabs=[]
    for k in range(0,len(bits),8):
        t=[0]
        for b in bits[k:k+8]: t += [v|b for v in t]
        tabs.append(t)
    out=array("Q")
    for g in gs:
        v=0
        for t in tabs: v|=t[g&255]; g>>=8
        out.append(v)
    return out
@cache
def disks(n,p):
    if p==2: return (1,) if n==2 else ()
    root=edge(0,p-1)
    out=array("Q")
    if n>p: out.extend(g|root for g in disks(n,p+1) if not g&root)
    for t in range(1,p-1):
        for j in range(n-p+1):
            A,B=disks(t+1+j,t+1),disks(n-t-j,p-t)
            if A and B:
                L=trans(A,[*range(t+1),*range(p,p+j)])
                R=trans(B,[*range(t,p),*range(p+j,n)])
                for a in L: out.extend((a|root)|b for b in R)
    return out

# Sufficient projection: rainbow spokes (x,a,b). Record a witness color
# c != a at b, and optionally require a to see a third color beyond 0,b.
# Canonical left spoke (0,1,2) by simultaneous color relabeling.
src=r'''
#include <algorithm>
#include <array>
#include <cstdint>
#include <cstdio>
using namespace std;
using W=uint64_t;
struct Bits{W w[64];};
static Bits good[64][16][4],see[64][16];
int main(){
 FILE*out=fopen("rows","wb");
 for(int n=6;n<=11;n++){
  int m=n-5,N=1<<(2*m),nw=(N+63)/64;
  for(int j=0;j<N;j++){
   int mask[64]={};
   for(int s=1;s<(1<<m);s++)mask[s]=mask[s&(s-1)]|1<<((j>>(2*__builtin_ctz(s)))&3);
   W bit=W(1)<<(j%64);
   for(int s=0;s<(1<<m);s++)for(int b=0;b<16;b++){
    for(int d=0;d<=min(3,__builtin_popcount((unsigned)(mask[s]|b)));d++)good[s][b][d].w[j/64]|=bit;
    if(mask[s]&b)see[s][b].w[j/64]|=bit;
   }
  }
  char nm[30];sprintf(nm,"g%d",n);FILE*f=fopen(nm,"rb");W g;
  while(fread(&g,8,1,f)){
   int adj[11]={},deg[11]={};
   for(int j=1;j<n;j++)for(int i=0;i<j;i++)if(g>>(j*(j-1)/2+i)&1){
    adj[i]|=1<<j;adj[j]|=1<<i;deg[i]++;deg[j]++;
   }
   W row[4]={};int ix=0;
   for(int A=1;A<4;A++)for(int B=1;B<4;B++)if(A!=B){
    int p[5]={2,1,0,A,B},bm[32]={};
    for(int s=1;s<32;s++)bm[s]=bm[s&(s-1)]|1<<p[__builtin_ctz(s)];
    const W* v[6];W ok[64];
    for(int j=5;j<n;j++)v[j-5]=good[adj[j]>>5][bm[adj[j]&31]][min(3,deg[j])].w;
    for(int w=0;w<nw;w++){ok[w]=v[0][w];for(int i=1;i<m;i++)ok[w]&=v[i][w];}
    for(int c=0;c<4;c++)if(c!=1)for(int u=0;u<2;u++)
     for(int d=0;d<4;d++)if(d!=A)for(int v=0;v<2;v++){
      const W *l=see[adj[0]>>5][1<<c].w,*r=see[adj[4]>>5][1<<d].w,
       *h=u?see[adj[1]>>5][15^(1|1<<2)].w:good[0][0][0].w,
       *z=v?see[adj[3]>>5][15^(1|1<<B)].w:good[0][0][0].w;
      for(int w=0;w<nw;w++)if(ok[w]&l[w]&r[w]&h[w]&z[w]){row[ix/64]|=W(1)<<(ix%64);break;}
      ix++;
     }
   }
   fwrite(row,8,4,out);
  }fclose(f);
 }fclose(out);
}
'''
with TemporaryDirectory() as td:
    D=Path(td)
    bad=sum(edge(i,j) for j in range(5) for i in range(j-1))
    keys=[]
    for n in range(6,12):
        with (D/f"g{n}").open("wb") as f:
            for p in range(6,n+1):
                gs=array("Q",(g for g in disks(n,p) if not g&bad))
                gs.tofile(f); keys.extend((n,p,g) for g in gs)
    (D/"t.cpp").write_text(src)
    subprocess.run(["g++","-O3","-std=c++17","t.cpp","-o","t"],cwd=D,check=True)
    t=time.monotonic()
    subprocess.run(["./t"],cwd=D,check=True)
    raw=(D/"rows").read_bytes()
    assert len(raw)==len(keys)*32
    reps={}
    for i,k in enumerate(keys):
        reps.setdefault(int.from_bytes(raw[i*32:(i+1)*32],"little"),k)
    print("seconds",round(time.monotonic()-t,2),"distinct projections",len(reps))
    mini=[]
    for x in sorted(reps,key=int.bit_count):
        if not any(x&y==y for y in mini): mini.append(x)
    print("minimal tables",len(mini),"size range",min(map(int.bit_count,mini)),max(map(int.bit_count,mini)))
    print("minimal sizes/representatives",[(x.bit_count(),reps[x]) for x in mini[:15]])
    if len(mini)<=250:
        import zlib,base64
        print("all minimal tables, little-endian 27-byte integers in zlib/base85:",
              base64.b85encode(zlib.compress(b"".join(x.to_bytes(27,"little") for x in mini),9)).decode())
    print("tables with empty projection",sum(raw[i*32:(i+1)*32]==bytes(32) for i in range(len(keys))))
```
