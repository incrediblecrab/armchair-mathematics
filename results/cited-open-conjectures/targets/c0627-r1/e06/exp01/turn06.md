```python
import ctypes as ct
import itertools as it
import math
import subprocess
import tempfile
from collections import Counter
from functools import lru_cache
from pathlib import Path
from random import Random
import numpy as np
import networkx as nx

# Close h=13..16 independently of the research log. Use the same digit
# criterion, but implement the one-cell adversarial recurrence directly.
A=np.array([(0,0,0),(0,1,1),(1,0,1),(1,1,0),(1,1,1)],dtype=np.int16)
grid=list(it.product(range(5),repeat=2))
pts=np.array([(*A[i],*A[j]) for i,j in grid],dtype=np.int16)
rad=4**np.arange(6)
w=np.array([-1,1,1,1,-2])
I=np.array([[(m>>i)&1 for i in range(5)] for m in range(1,31)],dtype=np.int16)

src=r"""
#include <algorithm>
#include <cstdint>
#include <cstring>
using W=uint64_t;
struct T { W x[25][64]; };
static int perm[5][64];
extern "C" void init() {
  int a[]={0,6,5,3,7};
  for(int c=0;c<5;c++) for(int k=0;k<64;k++) {
    int v=0;
    for(int d=0;d<3;d++) v|=((((k>>(2*d))&3)+((a[c]>>d)&1))&3)<<(2*d);
    perm[c][k]=v;
  }
}
template<int a> static void add(W *dst,const W *src,const int *p) {
  for(int k=0;k<64;k++) {
    W x=src[p[k]];
    if(a&1) x=((x&~W(0x1111111111111111ULL))>>1)|((x&W(0x1111111111111111ULL))<<3);
    if(a&2) x=((x&~W(0x000f000f000f000fULL))>>4)|((x&W(0x000f000f000f000fULL))<<12);
    if(a&4) x=(x>>16)|(x<<48);
    dst[k]|=x;
  }
}
extern "C" void phase(const unsigned char *e,int n,const T *L,int size,int b,int prior,T *out) {
  T bank[2][19], tmp;
  T *d=bank[0],*h=bank[1];
  d[0]=*L;
  for(int lo=n-1;lo>=0;--lo) {
    int z=e[lo];
    for(int m=std::max(0,size-lo);m<=std::min(size,n-lo);++m) {
      int u=std::min(24,prior+b*(size-m));
      int len=(u+1)*sizeof(tmp.x[0]);
      if(m) {
        int hi=std::min(24,prior+b*(size-m+1));
        std::memcpy(tmp.x,d[m-1].x,(hi+1)*sizeof(tmp.x[0]));
        for(int j=0;j<b;j++) for(int t=0;t<hi;t++) {
          W *dst=tmp.x[t],*s=tmp.x[t+1];
          const int *p=perm[z%5];
          switch(z/5) {
            case 0:add<0>(dst,s,p);break; case 1:add<6>(dst,s,p);break;
            case 2:add<5>(dst,s,p);break; case 3:add<3>(dst,s,p);break;
            case 4:add<7>(dst,s,p);break;
          }
        }
        std::memcpy(h[m].x,tmp.x,len);
        if(m<=n-lo-1)
          for(int t=0;t<=u;t++) for(int k=0;k<64;k++) h[m].x[t][k]&=d[m].x[t][k];
      } else std::memcpy(h[m].x,d[0].x,len);
    }
    std::swap(d,h);
  }
  std::memcpy(out->x,d[size].x,(std::min(24,prior)+1)*sizeof(tmp.x[0]));
}
"""
td=tempfile.TemporaryDirectory()
cc=Path(td.name)/"game.cc"
sofile=cc.with_suffix(".so")
cc.write_text(src)
subprocess.run(["g++","-O3","-march=native","-shared","-fPIC",str(cc),"-o",str(sofile)],check=True)
lib=ct.CDLL(str(sofile))
lib.init()
lib.phase.argtypes=[ct.c_char_p,ct.c_int,ct.c_void_p,ct.c_int,ct.c_int,ct.c_int,ct.c_void_p]
lib.phase.restype=None
def phase(E,L,size,b,prior):
    K=np.zeros_like(L)
    lib.phase(bytes(E),len(E),L.ctypes.data,size,b,prior,K.ctypes.data)
    return K

def pack(L):
    return np.packbits(L,axis=1,bitorder="little").view(np.uint64)
def even(E):
    basis={}
    masks=np.zeros(1,dtype=np.int32)
    for k,z in enumerate(E):
        v=1+sum(int(x)<<(d+1) for d,x in enumerate(pts[z]))
        m=1<<k
        while v and v.bit_length() in basis:
            u,n=basis[v.bit_length()]
            v^=u
            m^=n
        if v:
            basis[v.bit_length()]=(v,m)
        else:
            masks=np.concatenate((masks,masks^m))
    bits=((masks[:,None]>>np.arange(18))&1).astype(np.int16)
    sums=bits@pts[E]
    ev=np.zeros((25,4096),dtype=np.uint8)
    ev[24-bits.sum(1)//2,(-(sums//2)%4)@rad]=1
    return pack(ev)

@lru_cache(maxsize=1024)
def margins(degrees):
    out=[[] for _ in range(25)]
    for h in range(4):
        for v in it.product(*(range(int(d),3*int(c)+1,4) for d,c in zip(h*w%4,degrees))):
            out[24-sum(v)//4].append(v)
    return [np.array(x,dtype=np.int16).reshape(-1,5) for x in out]
def full(E):
    cap=np.zeros((5,5),dtype=np.int16)
    cap.ravel()[E]=3
    L=np.zeros((25,4096),dtype=np.uint8)
    cut=I@cap
    for t,(R,C) in enumerate(zip(margins(tuple(cap.sum(1)//3)),margins(tuple(cap.sum(0)//3)))):
        if not len(R) or not len(C): continue
        r=(-(R@A//4)%4)@rad[:3]
        c=(-(C@A//4)%4)@rad[:3]
        supply=R@I.T
        demand=np.minimum(cut[None,:,:],C[:,None,:]).sum(2)
        ok=np.ones((len(R),len(C)),dtype=bool)
        for k in range(30): ok &= supply[:,k,None]<=demand[None,:,k]
        x,y=np.nonzero(ok)
        L[t,r[x]+64*c[y]]=1
    return pack(L)
def wins(E,L,h):
    a=33-2*h
    for n,b,m,c in [(h,2,a,1),(a,1,h,2)]:
        K=phase(E,L,m,c,n*b)
        if int(K[0,0])&1 or int(phase(E,K,n,b,0)[0,0])&1:
            return True
    return False

perms=[(0,*p,4) for p in it.permutations([1,2,3])]
maps=[[1<<(5*(c[j] if s else r[i])+(r[i] if s else c[j])) for i,j in grid]
      for r in perms for c in perms for s in (0,1)]
seen=set()
hist=Counter()
lost=[]
norb=0
for holes in it.combinations(range(25),7):
    mask=sum(1<<j for j in holes)
    if mask in seen: continue
    orbit={sum(f[j] for j in holes) for f in maps}
    seen.update(orbit)
    norb+=1
    E=[j for j in range(25) if not(mask>>j&1)]
    e=even(E)
    f=None
    for h in range(13,17):
        if wins(E,e,h): stage="even"
        else:
            if f is None: f=full(E)
            if wins(E,f,h): stage="full"
            else:
                rng=Random(330018+17*mask+h)
                stage="full reordering" if any(wins(rng.sample(E,len(E)),f,h) for _ in range(5)) else "unresolved"
                if stage=="unresolved": lost.append((mask,h))
        hist[h,stage,"orbits"]+=1
        hist[h,stage,"labeled"]+=len(orbit)
assert (norb,len(seen))==(9552,480700)
for h in range(13,17):
    print("h",h,[(s,hist[h,s,"orbits"],hist[h,s,"labeled"]) for s in ("even","full","full reordering","unresolved") if hist[h,s,"orbits"]])
print("unresolved",len(lost),lost[:100])
ways={h:math.comb(18,h)*math.comb(18,33-2*h) for h in range(8,17)}
print("per-support assignments by h",ways,"total",sum(ways.values()),"all supports",len(seen)*sum(ways.values()))
print("h=8..12 labeled matrices",len(seen)*sum(ways[h] for h in range(8,13)))

# Independent positive certificate for a matrix outside the previously closed
# histogram classes, using ordinary modulo-16 margins and integral max flow.
missing={0,6,12,18,24,1,5}
E=[z for z in range(25) if z not in missing]
B=[3]*8+[2]*3+[1]*3+[0]*4
M=np.zeros((5,5),dtype=int)
M.ravel()[E]=4*np.array(B)+3
def direct_marg(cap):
    for h in range(16):
        for v in it.product(*(range(int(d),int(c)+1,16) for d,c in zip(h*w%16,cap))):
            if sum(v)==96: yield v
def witness(M):
    for R in direct_marg(M.sum(1)):
        for C in direct_marg(M.sum(0)):
            g=nx.DiGraph()
            for i in range(5):
                g.add_edge(10,i,capacity=R[i])
                g.add_edge(i+5,11,capacity=C[i])
            for i,j in grid: g.add_edge(i,j+5,capacity=int(M[i,j]))
            v,f=nx.maximum_flow(g,10,11)
            if v==96: return np.array([[f[i][j+5] for j in range(5)] for i in range(5)])
X=witness(M)
S=X.ravel()@pts
assert M.sum()==186 and X.sum()==96 and np.all((0<=X)&(X<=M)) and not np.any(S%16)
Y,P=X//4,X%4
assert np.all(Y.ravel()[E]<=B) and not np.any((P.ravel()@pts)%4)
print("M",M.tolist(),"X",X.tolist(),"integer sum",S.tolist(),"t",Y.sum(),
      "high residue",(Y.ravel()@pts%4).tolist(),
      "indexed witnesses from this profile",math.prod(math.comb(int(m),int(x)) for m,x in zip(M.flat,X.flat)))
td.cleanup()
```
