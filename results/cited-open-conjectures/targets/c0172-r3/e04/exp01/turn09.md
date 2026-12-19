```python
from array import array
from functools import cache
from pathlib import Path
from tempfile import TemporaryDirectory
from itertools import permutations, product
import base64, zlib, struct, subprocess, time

def edge(i,j):
    if i>j: i,j=j,i
    return 1<<(j*(j-1)//2+i)

def translate(gs,I):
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
                L=translate(A,[*range(t+1),*range(p,p+j)])
                R=translate(B,[*range(t,p),*range(p+j,n)])
                for a in L: out.extend((a|root)|b for b in R)
    return out

# Include EVERY spoke coloring. Of the five left-spoke types modulo S3,
# put rainbow first, so that one-ended anchored tables are also available.
perms=[(0,*p) for p in permutations((1,2,3))]
patterns=[]
end_anchor=0
for b,a in [(2,1),(1,1),(0,1),(1,0),(0,0)]:
    stab=[p for p in perms if p[b]==b and p[a]==a]
    for A,B in product(range(4),repeat=2):
        if (A,B)==min((p[A],p[B]) for p in stab):
            patterns.append((b,a,0,A,B))
    if (b,a)==(2,1): end_anchor=len(patterns)
assert len(patterns)==51 and end_anchor==16

def size(p):
    b,a,x,A,B=p
    return 25*(5 if b==0 else 2)*(5 if a==A else 2)*(5 if B==0 else 2)
anchor=sum(map(size,patterns[:16]))
total=sum(map(size,patterns))
print("records per anchored/full table",anchor,total,flush=True)

src=r'''
#include <algorithm>
#include <array>
#include <cstdint>
#include <cstdio>
#include <cassert>
#include <vector>
using namespace std;
using W=uint64_t;
struct Bits{W w[64];};
static Bits good[64][16][4],ask[64][16][5];
int pc(int x){return __builtin_popcount((unsigned)x);}
int main(){
 FILE *f=fopen("p","r");vector<array<int,5>> pats;array<int,5> pa;
 while(fscanf(f,"%d%d%d%d%d",&pa[0],&pa[1],&pa[2],&pa[3],&pa[4])==5)pats.push_back(pa);
 fclose(f);
 for(int n=6;n<=11;n++){
  int m=n-5,N=1<<(2*m),nw=(N+63)/64;
  for(int j=0;j<N;j++){
   int mask[64]={};
   for(int s=1;s<(1<<m);s++)mask[s]=mask[s&(s-1)]|1<<((j>>(2*__builtin_ctz(s)))&3);
   W bit=W(1)<<(j%64);
   for(int s=0;s<(1<<m);s++)for(int b=0;b<16;b++){
    int z=mask[s]|b;
    for(int d=0;d<=min(3,pc(z));d++)good[s][b][d].w[j/64]|=bit;
    if(pc(b)!=1&&pc(b)!=2)continue;
    int h=0;ask[s][b][h++].w[j/64]|=bit;
    if(pc(b)==1)for(int c=0;c<4;c++)if(!(b>>c&1)){
     if(pc(z)>=3||(z>>c&1))ask[s][b][h].w[j/64]|=bit;
     h++;
    }
    if(pc(z)>=3)ask[s][b][h].w[j/64]|=bit;
   }
  }
  char nm[30];sprintf(nm,"g%d",n);f=fopen(nm,"rb");
  sprintf(nm,"r%d",n);FILE *out=fopen(nm,"wb");W g;
  while(fread(&g,8,1,f)){
   int adj[11]={},deg[11]={};
   for(int j=1;j<n;j++)for(int i=0;i<j;i++)if(g>>(j*(j-1)/2+i)&1){
    adj[i]|=1<<j;adj[j]|=1<<i;deg[i]++;deg[j]++;
   }
   W row[1024]={};int ix=0;
   for(auto &p:pats){
    int bm[32]={},sz[5];
    for(int s=1;s<32;s++)bm[s]=bm[s&(s-1)]|1<<p[__builtin_ctz(s)];
    const W* v[6];W ok[64];int which[64],len=0;const W*q[5][5];
    for(int i=0;i<5;i++){
     int b=bm[adj[i]&31];sz[i]=pc(b)==1?5:2;
     for(int h=0;h<sz[i];h++)q[i][h]=ask[adj[i]>>5][b][h].w;
    }
    for(int i=5;i<n;i++)v[i-5]=good[adj[i]>>5][bm[adj[i]&31]][min(3,deg[i])].w;
    for(int w=0;w<nw;w++){
     W z=v[0][w];for(int i=1;i<m;i++)z&=v[i][w];
     if(z){which[len++]=w;ok[w]=z;}
    }
    if(!len){ix+=sz[0]*sz[1]*sz[2]*sz[3]*sz[4];continue;}
    for(int l=0;l<sz[0];l++)for(int u=0;u<sz[1];u++)for(int h=0;h<sz[2];h++)
     for(int t=0;t<sz[3];t++){
      const W *L=q[0][l],*U=q[1][u],*H=q[2][h],*T=q[3][t];
      unsigned need=31;
      for(int k=0;k<len && need;k++){
       int w=which[k];W z=ok[w]&L[w]&U[w]&H[w]&T[w];
       if(z)for(unsigned b=need;b;b&=b-1){
        int r=__builtin_ctz(b);
        if(z&q[4][r][w]){row[(ix+r)/64]|=W(1)<<((ix+r)%64);need^=1u<<r;}
       }
      }
      ix+=5;
     }
   }
   assert(ix==TOTAL);
   fwrite(row,1,(ix+7)/8,out);
  }fclose(f);fclose(out);
 }
}
'''
with TemporaryDirectory() as td:
    d=Path(td)
    bad=sum(edge(i,j) for j in range(5) for i in range(j-1))
    keys={}
    for n in range(6,12):
        gs=array('Q')
        for p in range(6,n+1): gs.extend(g for g in disks(n,p) if not g&bad)
        keys[n]=gs
        with (d/f'g{n}').open('wb') as f: gs.tofile(f)
    (d/'p').write_text(''.join(' '.join(map(str,p))+'\n' for p in patterns))
    (d/'q.cpp').write_text(src.replace('TOTAL',str(total)))
    subprocess.run(['g++','-O3','-std=c++17','q.cpp','-o','q'],cwd=d,check=True)
    t=time.monotonic()
    subprocess.run(['./q'],cwd=d,check=True)
    print("full joint-query seconds",round(time.monotonic()-t,2),flush=True)
    a_mask=(1<<anchor)-1
    reps,ar={},{}
    for n in range(6,12):
        with (d/f'r{n}').open('rb') as f:
            for g in keys[n]:
                row=f.read((total+7)//8)
                assert len(row)==(total+7)//8
                x=int.from_bytes(row,'little')
                reps.setdefault(x,g)
                ar.setdefault(x&a_mask,g)
            assert not f.read(1)
        print("through",n,"unique anchored/full",len(ar),len(reps),flush=True)
    for name,R in [('anchored',ar),('unrestricted',reps)]:
        mini=[]
        for x in sorted(R,key=int.bit_count):
            if not any((x&y)==y for y in mini): mini.append(x)
        print(name,"minimal",len(mini),"weight range",mini[0].bit_count(),mini[-1].bit_count(),
              "first representatives",[R[x] for x in mini[:8]],"elapsed",round(time.monotonic()-t,2),flush=True)
        if name=='anchored' and len(mini)<=800:
            data=b''.join(struct.pack('<Q',R[x]) for x in mini)
            print("anchored representatives zlib/base85:",base64.b85encode(zlib.compress(data,9)).decode(),flush=True)
```
