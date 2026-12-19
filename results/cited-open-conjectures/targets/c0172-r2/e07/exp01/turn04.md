```python
from itertools import product
from collections import Counter, defaultdict
from pathlib import Path
import tempfile, subprocess, shutil
import numpy as np

work = Path(tempfile.mkdtemp(prefix="pentajoin_"))
common = r'''
from itertools import product
from functools import reduce
from operator import or_
import numpy as np

def canon(w):
    d={}
    return tuple(d.setdefault(c,len(d)) for c in w)
def bits(s):
    s=int(s)
    while s:
        b=s&-s
        yield b.bit_length()-1
        s-=b
def union(it): return reduce(or_,it,0)
def cm(cs): return union(1<<int(c) for c in cs)
aw=list(product(range(4),repeat=5))
W=[w for w in aw if w==canon(w)]
P=[w for w in W if len(set(w))==3 and all(w[i-1]!=w[i] for i in range(5))]
profiles=[(w,0) for w in W]+[(w,t) for w in P for t in (1,2)]
ix={z:i for i,z in enumerate(profiles)}
act=[(k,d) for k,d in product(range(5),(1,-1))]
def orient(w,g): return tuple(w[(g[0]+g[1]*i)%5] for i in range(5))
perm=[[ix[canon(orient(w,g)),t] for w,t in profiles] for g in act]
def rot(s,g): return sum(1<<perm[g][i] for i in bits(s))
seeds=[int(h,16) for h in """007b044001500000 01fb001001500000 057f800001fc0000 067a006001500000 075a84e001305080 155cccc801926480 157cc80001d80000 15f8080eda002400 15f9111001db0000 15fa808488005080 1ff8023000500000 1ff8028000b43000 1ff8028280003000 1ff8080280002400""".split()]
F=sorted({rot(s,g) for s in seeds for g in range(10)})
L,R,O,H=(0,1,2,6,5),(0,5,6,3,4),tuple(range(5)),(2,3,6)
N=[set() for _ in range(7)]
for cyc in (L,R,O,H):
    for i,v in enumerate(cyc):
        N[v].add(cyc[i-1]); N[cyc[i-1]].add(v)
def options(w):
    key=canon(w)
    yield ix[key,0],(15,)*5
    if key in P:
        ms=tuple((1<<w[i-1])|(1<<w[(i+1)%5]) for i in range(5))
        yield ix[key,1],tuple(m|(15^cm(w)) for m in ms)
        yield ix[key,2],ms
def passes(a,b):
    return all(m.bit_count()>=3 or (m&r)==r for m,r in zip(a,b))
def junction():
    rule=np.zeros((2,61,61),dtype=np.uint64)
    for c in product(range(4),repeat=7):
        if c!=canon(c): continue
        op=[list(options(tuple(c[v] for v in cyc))) for cyc in (L,R,O)]
        base=[cm(c[u] for u in ns) for ns in N]
        tm=cm(c[u] for u in H)
        for g in (0,1):
            if g and tm.bit_count()!=3: continue
            for (i,a),(j,b) in product(*op[:2]):
                m=base[:]
                if g:
                    for v in H: m[v]|=15^tm
                for cyc,ms in ((L,a),(R,b)):
                    for v,z in zip(cyc,ms):m[v]|=z
                if min(m[v].bit_count() for v in (5,6))<3:continue
                h=sum(1<<z for z,rs in op[2] if passes(m[:5],rs))
                rule[g,i,j]|=np.uint64(h)
    return rule
shapes=[k for k in product(range(5),repeat=5) if sum(k)==5 and k==min(k[i:]+k[:i] for i in range(5))]
def sleeve(k):
    s=0; fs=[]
    for i,n in enumerate(k):
        for j in range(n):
            fs.append((i,5+s,5+(s+1)%5)); s=(s+1)%5
        fs.append((i,(i+1)%5,5+s))
    return fs
def caps():
    C=[0]*32
    for w in W:
        for h in range(4):
            for M in range(32):
                m=[cm((h,w[i-1],w[(i+1)%5])) for i in range(5)]
                hub=cm(w)
                for i in bits(M):
                    j=(i+1)%5
                    e=15^cm((h,w[i],w[j]))
                    if e.bit_count()!=1:break
                    hub|=e;m[i]|=e;m[j]|=e
                else:
                    if hub.bit_count()>=3:
                        C[M]|=sum(1<<z for z,r in options(w) if passes(m,r))
    return C
'''
(work/"common.py").write_text(common)
exec(common)
J=junction()
np.save(work/"J.npy",J)
finish=np.uint64((1<<51)-1)
bad=[]
for g in (0,1):
    for a in range(72):
        for b in range(72):
            if not np.any(J[g][np.ix_(list(bits(F[a])),list(bits(F[b])))] & finish):
                bad.append((g,a,b))
print("abstract pairs with no finished word, (guard,left index,right index)",bad,flush=True)
assert len(bad)==4 and all(g==1 for g,a,b in bad)

# Compute the immediate sleeve guarantees simultaneously for all markings.
cpp=r'''
#include <cstdio>
#include <cstdint>
#include <cstring>
using U=uint64_t;
int c[1024][5],id[1024][3],rep[51],sp[1024],f[10][3];
U tab[61][1024];
int main(){
for(int w=0;w<1024;w++){
 int z=w,u=0;for(int i=4;i>=0;i--){c[w][i]=1<<(z%4);u|=c[w][i];z/=4;} sp[w]=15^u;
 for(auto &x:id[w])if(scanf("%d",&x)!=1)return 1;
}
for(auto &x:rep)if(scanf("%d",&x)!=1)return 2;
int k[5];while(scanf("%d%d%d%d%d",k,k+1,k+2,k+3,k+4)==5){
 int n=0,s=0,adj[10]={},touch[1024]={};
 auto face=[&](int a,int b,int c){
 f[n][0]=a;f[n][1]=b;f[n][2]=c;touch[1<<n]=(1<<a)|(1<<b)|(1<<c);n++;
 adj[a]|=(1<<b)|(1<<c);adj[b]|=(1<<a)|(1<<c);adj[c]|=(1<<a)|(1<<b);};
 for(int i=0;i<5;i++){for(int j=0;j<k[i];j++){face(i,5+s,5+(s+1)%5);s=(s+1)%5;} face(i,(i+1)%5,5+s);}
 for(int m=1;m<1024;m++)touch[m]=touch[m&-m]|touch[m&(m-1)];
 memset(tab,0,sizeof tab);
 for(int a:rep)for(int b=0;b<1024;b++){
  int x[10],seen[10]={},R=0;
  for(int i=0;i<5;i++){x[i]=c[a][i];x[i+5]=c[b][i];}
  for(int i=0;i<10;i++){
   for(int m=adj[i];m;m&=m-1)seen[i]|=x[__builtin_ctz(m)];
   if(__builtin_popcount(x[f[i][0]]|x[f[i][1]]|x[f[i][2]])==3)R|=1<<i;
  }
  int A[3]={},B[3]={};
  for(int i=0;i<5;i++){
   if(__builtin_popcount(seen[i])<3)A[2]|=1<<i;
   if(__builtin_popcount(seen[i]|sp[a])<3)A[1]|=1<<i;
   if(__builtin_popcount(seen[i+5])<3){
    B[0]|=1<<(i+5);
    if(!(sp[b]&seen[i+5])) B[1]|=1<<(i+5);
   }
  }
  for(int m=R;;m=(m-1)&R){
   int u=1023^touch[m];U v=0;
   for(int t=0;t<3;t++)if(id[b][t]>=0 && !(B[t]&u))v|=U(1)<<id[b][t];
   for(int t=0;t<3;t++)if(id[a][t]>=0 && !(A[t]&u))tab[id[a][t]][m]|=v;
   if(!m)break;
  }
 }
 if(fwrite(tab,sizeof tab,1,stdout)!=1)return 3;
}}
'''
(work/"s.cpp").write_text(cpp)
subprocess.run([shutil.which("c++") or "g++","-O3","-std=c++11",str(work/"s.cpp"),"-o",str(work/"s")],check=True)
rows=[*[tuple(ix.get((canon(w),t),-1) for t in range(3)) for w in aw],[aw.index(w) for w in W],*shapes]
inp="\n".join(" ".join(map(str,row)) for row in rows).encode()
with (work/"T.bin").open("wb") as fd:
    subprocess.run([str(work/"s")],input=inp,stdout=fd,check=True)
T=np.memmap(work/"T.bin",np.uint64,mode="r",shape=(25,61,1024))
C=caps()
assert all(any(f&s==f for f in F) for s in C)
ALL=(1<<61)-1
crit=defaultdict(list)
for g,a,b in bad:
    for side,tar,other in ((0,a,b),(1,b,a)):
        table=J[g] if not side else J[g].T
        dead=sum(1<<i for i in range(61)
                 if not np.any(table[i,list(bits(F[other]))]&finish))
        assert F[tar]&dead==F[tar]
        for m,s in enumerate(C):
            if (s&F[tar])==F[tar] and s&~dead==0:
                crit[side,tar,other].append(("cap",m))
        # Transform target and dead set to the sleeve's local coordinates.
        # The stored orientation maps junction-indexed words to local words.
        for ag in range(10):
            t=np.uint64(rot(F[tar],ag)); forbid=np.uint64(ALL^rot(dead,ag))
            for ki,tab in enumerate(T):
                for fi,f in enumerate(F):
                    X=np.bitwise_or.reduce(tab[list(bits(f))],axis=0)
                    assert X.shape==(1024,)
                    for m in np.flatnonzero(((X&t)==t)&((X&forbid)==0)):
                        crit[side,tar,other].append((ki,fi,int(m),ag))
        vals=crit[side,tar,other]
        print("side,target,opposite",side,tar,other,"critical cap/sleeve descriptions",len(vals),
              "shape/orientation histogram", sorted(Counter((z[0],z[-1]) for z in vals if len(z)==4).items()),
              "examples",vals[:3],flush=True)

import pickle
with (work/"critical.pickle").open("wb") as fd:pickle.dump(dict(crit),fd)
print("private run directory",work,"/ shared between runs if sandbox persists")
```
