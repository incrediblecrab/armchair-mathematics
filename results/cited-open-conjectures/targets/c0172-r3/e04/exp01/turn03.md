```python
from array import array
from functools import cache
from pathlib import Path
from tempfile import TemporaryDirectory
import itertools, subprocess, time
from collections import Counter
import numpy as np

def E(i,j):
    i,j = sorted((i,j))
    return 1 << (j*(j-1)//2+i)

def translate(gs,I):
    if I == list(range(len(I))):
        return gs
    bits = [E(I[i],I[j]) for j in range(len(I)) for i in range(j)]
    tabs=[]
    for k in range(0,len(bits),8):
        T=[0]
        for b in bits[k:k+8]:
            T += [z|b for z in T]
        tabs.append(T)
    out=array('Q')
    for g in gs:
        z=0
        for T in tabs:
            z |= T[g&255]
            g >>= 8
        out.append(z)
    return out

@cache
def disks(n,p):
    if p==2:
        return (1,) if n==2 else ()
    root=E(0,p-1)
    out=array('Q')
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

src=r'''
#include <algorithm>
#include <array>
#include <cstdint>
#include <cstdio>
#include <cstdlib>
#include <vector>
using namespace std;
using W=uint64_t;
struct Bits { W w[64]; };
static Bits good[64][16][4],see[64][16][4];
int main(int argc,char**argv){
 int n=atoi(argv[1]),m=n-5,N=1<<(2*m),nw=(N+63)/64;
 FILE *f=fopen("patterns","r");vector<array<int,5>> pats;array<int,5>P;
 while(fscanf(f,"%d%d%d%d%d",&P[0],&P[1],&P[2],&P[3],&P[4])==5)pats.push_back(P);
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
 char tmp[64];sprintf(tmp,"g%d",n);f=fopen(tmp,"rb");
 sprintf(tmp,"fan%d",n);FILE *out=fopen(tmp,"wb");
 W g;while(fread(&g,8,1,f)){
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
     int hits=0;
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
def run():
    pats=[]
    for t in itertools.product(range(4),repeat=4):
        seq=[v for v in dict.fromkeys(t) if v]
        if seq==list(range(1,len(seq)+1)):
            pats.append((*t[:2],0,*t[2:]))
    bad=sum(E(i,j) for j in range(5) for i in range(j-1))
    with TemporaryDirectory() as td:
        D=Path(td)
        (D/"fan.cpp").write_text(src)
        (D/"patterns").write_text(''.join(' '.join(map(str,p))+'\n' for p in pats))
        subprocess.run(["g++","-O3","-std=c++17","fan.cpp","-o","fan"],cwd=D,check=True)
        ts=time.monotonic()
        M=[]
        for n in range(6,12):
            with (D/f"g{n}").open("wb") as f:
                for p in range(6,n+1):
                    array("Q",(g for g in disks(n,p) if not g&bad)).tofile(f)
            subprocess.run(["./fan",str(n)],cwd=D,check=True)
            M.append(np.fromfile(D/f"fan{n}",dtype='u1').reshape(-1,len(pats)))
            U=np.bitwise_and.reduce(np.concatenate(M),axis=0)
            print("order",n,"new sectors",len(M[-1]),"common fan records through order",sum(int(x).bit_count() for x in U),"seconds",round(time.monotonic()-ts,2),flush=True)
        M=np.concatenate(M)
        F,cnt=np.unique(M,axis=0,return_counts=True)
        wt=np.array([i.bit_count() for i in range(16)])[F].sum(axis=1)
        print("common records",[(p,int(z)) for p,z in zip(pats,U) if z])
        print("table count",len(F),"weakest tables (size,multiplicity)",[(int(wt[i]),int(cnt[i])) for i in np.argsort(wt)[:16]])
        mins=[]
        for i in np.argsort(wt):
            if not any(np.all((F[j]&F[i])==F[j]) for j in mins):
                mins.append(i)
                if len(mins)>100:
                    break
        print("minimal projected tables (cutoff 101):",len(mins))
        for i in mins[:4]:
            print("minimal",int(wt[i]),"row",F[i].tobytes().hex())
run()
```
