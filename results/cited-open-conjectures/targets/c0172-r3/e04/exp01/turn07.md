```python
from array import array
from functools import cache
from pathlib import Path
from tempfile import TemporaryDirectory
import subprocess, time, collections, struct, base64, zlib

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

# Exact joint tables on rainbow spokes, now including all five masks.
# Baseline colors are supplied by the induced path. Below three colors,
# keep the exact mask; at three colors replace it by TOP. At each coordinate
# store the downward closure in this poset (TOP dominates every value).
src=r'''
#include <algorithm>
#include <array>
#include <cstdint>
#include <cstdio>
#include <cassert>
using namespace std;
using W=uint64_t;
struct Bits {W w[64];};
static Bits good[64][16][4],ask[64][16][5];
int count(int b){return __builtin_popcount((unsigned)b);}
int levels(int b){return count(b)==1?5:2;}
int main(){
 FILE*out=fopen("rows","wb");
 for(int n=6;n<=11;n++){
  int m=n-5,N=1<<(2*m),nw=(N+63)/64;
  for(int j=0;j<N;j++){
   int mask[64]={};
   for(int s=1;s<(1<<m);s++)mask[s]=mask[s&(s-1)]|1<<((j>>(2*__builtin_ctz(s)))&3);
   W bit=W(1)<<(j%64);
   for(int s=0;s<(1<<m);s++)for(int b=0;b<16;b++){
    int z=mask[s]|b;
    for(int d=0;d<=min(3,count(z));d++)good[s][b][d].w[j/64]|=bit;
    if(count(b)!=1&&count(b)!=2)continue;
    int h=0;
    ask[s][b][h++].w[j/64]|=bit;
    if(count(b)==1)for(int c=0;c<4;c++)if(!(b>>c&1)){
      if(count(z)>=3||(z>>c&1))ask[s][b][h].w[j/64]|=bit;
      h++;
    }
    if(count(z)>=3)ask[s][b][h].w[j/64]|=bit;
   }
  }
  char nm[30];sprintf(nm,"g%d",n);FILE*f=fopen(nm,"rb");W g;
  while(fread(&g,8,1,f)){
   int adj[11]={},deg[11]={};
   for(int j=1;j<n;j++)for(int i=0;i<j;i++)if(g>>(j*(j-1)/2+i)&1){
    adj[i]|=1<<j;adj[j]|=1<<i;deg[i]++;deg[j]++;
   }
   W row[29]={};int ix=0;
   for(int A=1;A<4;A++)for(int B=1;B<4;B++)if(A!=B){
    int p[5]={2,1,0,A,B},bm[32]={},sz[5];
    for(int s=1;s<32;s++)bm[s]=bm[s&(s-1)]|1<<p[__builtin_ctz(s)];
    const W* v[6];W ok[64];const W*q[5][5];
    for(int i=0;i<5;i++){
      int b=bm[adj[i]&31];sz[i]=levels(b);
      for(int h=0;h<sz[i];h++)q[i][h]=ask[adj[i]>>5][b][h].w;
    }
    for(int i=5;i<n;i++)v[i-5]=good[adj[i]>>5][bm[adj[i]&31]][min(3,deg[i])].w;
    for(int w=0;w<nw;w++){ok[w]=v[0][w];for(int i=1;i<m;i++)ok[w]&=v[i][w];}
    for(int l=0;l<5;l++)for(int u=0;u<2;u++)for(int h=0;h<sz[2];h++)
     for(int t=0;t<2;t++)for(int r=0;r<5;r++,ix++){
      const W *L=q[0][l],*U=q[1][u],*H=q[2][h],*T=q[3][t],*R=q[4][r];
      for(int w=0;w<nw;w++)if(ok[w]&L[w]&U[w]&H[w]&T[w]&R[w]){
       row[ix/64]|=W(1)<<(ix%64);break;
      }
     }
   }
   assert(ix==1800);fwrite(row,8,29,out);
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
                gs.tofile(f); keys.extend(gs)
    assert len(keys)==116294
    (D/"t.cpp").write_text(src)
    subprocess.run(["g++","-O3","-std=c++17","t.cpp","-o","t"],cwd=D,check=True)
    t=time.monotonic()
    subprocess.run(["./t"],cwd=D,check=True)
    print("joint lookup seconds",round(time.monotonic()-t,2),flush=True)
    raw=(D/"rows").read_bytes()
    assert len(raw)==len(keys)*232
    reps={}
    for i,g in enumerate(keys):
        reps.setdefault(int.from_bytes(raw[i*232:(i+1)*232],"little"),g)
    mini=[]
    for x in sorted(reps,key=int.bit_count):
        if not any(x&y==y for y in mini): mini.append(x)
    print("distinct exact rainbow-spoke tables",len(reps),"minimal",len(mini),
          "minimal sizes",sorted(collections.Counter(map(int.bit_count,mini)).items()),flush=True)
    codes=b''.join(struct.pack("<Q",reps[x]) for x in mini)
    print("minimal graph codes, little-endian uint64 zlib/base85:",base64.b85encode(zlib.compress(codes,9)).decode())
    print("first ten graph codes",[reps[x] for x in mini[:10]])
```
