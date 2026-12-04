```python
from array import array
from functools import cache
from pathlib import Path
from tempfile import TemporaryDirectory
from itertools import permutations, product
import subprocess, time

def E(i,j):
    i,j=sorted((i,j))
    return 1<<(j*(j-1)//2+i)

def translate(gs,I):
    if I==list(range(len(I))):
        return gs
    bits=[E(I[i],I[j]) for j in range(len(I)) for i in range(j)]
    tabs=[]
    for k in range(0,len(bits),8):
        t=[0]
        for b in bits[k:k+8]:
            t += [v|b for v in t]
        tabs.append(t)
    out=array("Q")
    for g in gs:
        v=0
        for t in tabs:
            v|=t[g&255]
            g>>=8
        out.append(v)
    return out

@cache
def disks(n,p):
    if p==2:
        return (1,) if n==2 else ()
    root=E(0,p-1)
    out=array("Q")
    if n>p:
        out.extend(g|root for g in disks(n,p+1) if not g&root)
    for t in range(1,p-1):
        for j in range(n-p+1):
            A,B=disks(t+1+j,t+1),disks(n-t-j,p-t)
            if A and B:
                L=translate(A,[*range(t+1),*range(p,p+j)])
                R=translate(B,[*range(t,p),*range(p+j,n)])
                for a in L:
                    out.extend((a|root)|b for b in R)
    return out

# State = (a,b, incoming requirement at a,b, outgoing requirement at a,b).
# A mask requirement means "see at least one color in this set".
# Two disjoint extra-color sets at b, disjoint also from color(a), certify b.
def split(base):
    for c in range(4):
        if base>>c&1:
            s=1<<c
            yield s,base^s
            yield base^s,s

states=[]
for a,b in product(range(4),repeat=2):
    if b:
        extra=15^(1|(1<<b))
        at_a=[(15,extra),(extra,15)]
    else:
        at_a=list(split(14))
    for ai,ao in at_a:
        for bi,bo in split(15^(1<<a)):
            states.append((a,b,ai,bi,ao,bo))

perms=[(0,*p) for p in permutations((1,2,3))]
mt=[[sum(1<<p[c] for c in range(4) if m>>c&1) for m in range(16)] for p in perms]
@cache
def normal(q):
    b,a,A,B,*ms=q
    return min((p[b],p[a],0,p[A],p[B],*(t[m] for m in ms)) for p,t in zip(perms,mt))

queries={}
pairs=[]
for i,(a,b,ai,bi,ao,bo) in enumerate(states):
    for j,(A,B,AI,BI,AO,BO) in enumerate(states):
        q=normal((b,a,A,B,bo,ao,AI,BI))
        pairs.append(queries.setdefault(q,len(queries)))

src=r'''
#include <algorithm>
#include <array>
#include <cstdint>
#include <cstdio>
#include <vector>
#include <map>
using namespace std;
using W=uint64_t;
struct Bits{W w[64];};
static Bits good[64][16][4],see[64][16];
struct Q{int id,M[4];};
int main(){
 int nq; FILE*f=fopen("queries","r");fscanf(f,"%d",&nq);
 map<array<int,5>, vector<Q>> groups;
 for(int i=0;i<nq;i++){array<int,5>p;Q q;q.id=i;
   for(int &x:p)fscanf(f,"%d",&x);
   for(int &x:q.M)fscanf(f,"%d",&x);
   groups[p].push_back(q);
 } fclose(f);
 vector<unsigned char> live(nq,1); int endpoints[]={0,1,3,4};
 for(int n=6;n<=11;n++){
   int m=n-5,N=1<<(2*m),nw=(N+63)/64;
   for(int j=0;j<N;j++){
     int mask[64]={};
     for(int s=1;s<(1<<m);s++)mask[s]=mask[s&(s-1)]|1<<((j>>(2*__builtin_ctz(s)))&3);
     W bit=W(1)<<(j%64);
     for(int s=0;s<(1<<m);s++)for(int b=0;b<16;b++){
       int z=mask[s]|b;
       for(int d=0;d<=min(3,__builtin_popcount((unsigned)z));d++)good[s][b][d].w[j/64]|=bit;
       if(mask[s]&b)see[s][b].w[j/64]|=bit;
     }
   }
   char name[32];sprintf(name,"g%d",n);f=fopen(name,"rb");
   W g;while(fread(&g,8,1,f)){
     int adj[11]={},deg[11];
     for(int j=1;j<n;j++)for(int i=0;i<j;i++)if(g>>(j*(j-1)/2+i)&1){
       adj[j]|=1<<i;adj[i]|=1<<j;
     }
     for(int i=0;i<n;i++)deg[i]=min(3,__builtin_popcount((unsigned)adj[i]));
     for(auto &[p,qs]:groups){
       if(qs.empty())continue;
       int bm[32]={};for(int s=1;s<32;s++)bm[s]=bm[s&(s-1)]|1<<p[__builtin_ctz(s)];
       W ok[64];const W *v[6],*T[4][16];
       for(int i=5;i<n;i++)v[i-5]=good[adj[i]>>5][bm[adj[i]&31]][deg[i]].w;
       for(int w=0;w<nw;w++){ok[w]=v[0][w];for(int i=1;i<m;i++)ok[w]&=v[i][w];}
       for(int h=0;h<4;h++){
         int i=endpoints[h];
         for(int M=1;M<16;M++)
           T[h][M]=(bm[adj[i]&31]&M)?good[0][0][0].w:see[adj[i]>>5][M].w;
       }
       size_t keep=0;
       for(auto &q:qs){
         const W *u=T[0][q.M[0]],*v1=T[1][q.M[1]],*y=T[2][q.M[2]],*z=T[3][q.M[3]];
         bool sat=false;
         for(int w=0;w<nw;w++)if(ok[w]&u[w]&v1[w]&y[w]&z[w]){sat=true;break;}
         if(sat)qs[keep++]=q;else live[q.id]=0;
       } qs.resize(keep);
     }
   } fclose(f);
   sprintf(name,"common%d",n);f=fopen(name,"wb");fwrite(live.data(),1,nq,f);fclose(f);
 }
}
'''
def findcycle(adj,k):
    for start in range(len(states)):
        if not adj[start]:
            continue
        @cache
        def extend(i,mask,steps):
            if not steps:
                return () if start in adj[i] and mask.bit_count()>=3 else None
            for j in adj[i]:
                tail=extend(j,mask|1<<states[j][0],steps-1)
                if tail is not None:
                    return (j,*tail)
        tail=extend(start,1<<states[start][0],k-1)
        if tail is not None:
            return (start,*tail)

with TemporaryDirectory() as td:
    D=Path(td)
    with (D/"queries").open("w") as f:
        print(len(queries),file=f)
        for q in queries:
            print(*q,file=f)
    bad=sum(E(i,j) for j in range(5) for i in range(j-1))
    for n in range(6,12):
        with (D/f"g{n}").open("wb") as f:
            for p in range(6,n+1):
                array("Q",(g for g in disks(n,p) if not g&bad)).tofile(f)
    (D/"test.cpp").write_text(src)
    subprocess.run(["g++","-O3","-std=c++17","test.cpp","-o","test"],cwd=D,check=True)
    t=time.monotonic()
    subprocess.run(["./test"],cwd=D,check=True)
    print("spoke states",len(states),"canonical joint queries",len(queries),"test seconds",round(time.monotonic()-t,2))
    for n in range(6,12):
        live=(D/f"common{n}").read_bytes()
        S=len(states)
        adj=[[j for j in range(S) if live[pairs[i*S+j]]] for i in range(S)]
        print("through",n,"common queries",sum(live),"common transitions",sum(map(len,adj)))
        for k in (3,4,5):
            cyc=findcycle(adj,k)
            print("  length",k,"universal sufficient protocol:",None if cyc is None else [states[i] for i in cyc])
```
