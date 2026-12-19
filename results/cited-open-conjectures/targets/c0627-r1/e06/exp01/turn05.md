```python
import ctypes as ct
import itertools as it
import subprocess
import tempfile
import time
from collections import Counter
from pathlib import Path
from random import Random
import numpy as np

start = time.monotonic()
native = r"""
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
        for(int d=0;d<3;d++)
            v|=((((k>>(2*d))&3)+((a[c]>>d)&1))&3)<<(2*d);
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
static void expand(T &v,int z,int b,int hi) {
    const int *p=perm[z%5];
    for(int j=0;j<b;j++) for(int t=0;t<std::min(hi,24);t++) {
        W *dst=v.x[t], *src=v.x[t+1];
        switch(z/5) {
        case 0:add<0>(dst,src,p);break; case 1:add<6>(dst,src,p);break;
        case 2:add<5>(dst,src,p);break; case 3:add<3>(dst,src,p);break;
        case 4:add<7>(dst,src,p);break;
        }
    }
}
extern "C" void ph(const unsigned char *e,int n,const T *L,int size,int b,int block,int prior,T *out) {
    T banks[2][19], tmp;
    T *d=banks[0],*h=banks[1];
    d[0]=*L;
    for(int lo=((n-1)/block)*block;lo>=0;lo-=block) {
        int k=std::min(block,n-lo);
        for(int m=std::max(0,size-lo);m<=std::min(size,n-lo);m++) {
            int u=std::min(24,prior+b*(size-m));
            bool first=true;
            for(int pat=0;pat<(1<<k);pat++) {
                int s=__builtin_popcount((unsigned)pat);
                if(m-s<0 || m-s>n-lo-k) continue;
                int hi=std::min(24,prior+b*(size-m+s));
                const T *v=&d[m-s];
                if(s) {
                    std::memcpy(tmp.x,v->x,(hi+1)*sizeof(tmp.x[0]));
                    for(int i=0;i<k;i++) if(pat>>i&1) expand(tmp,e[lo+i],b,hi);
                    v=&tmp;
                }
                if(first) std::memcpy(h[m].x,v->x,(u+1)*sizeof(tmp.x[0]));
                else for(int t=0;t<=u;t++) for(int j=0;j<64;j++) h[m].x[t][j]&=v->x[t][j];
                first=false;
            }
        }
        std::swap(d,h);
    }
    std::memcpy(out->x,d[size].x,(std::min(24,prior)+1)*sizeof(out->x[0]));
}
"""
tmpdir = tempfile.TemporaryDirectory()
src = Path(tmpdir.name)/"digit.cc"
lib = src.with_suffix(".so")
src.write_text(native)
subprocess.run(["g++","-O3","-march=native","-shared","-fPIC",str(src),"-o",str(lib)],check=True)
so = ct.CDLL(str(lib))
so.init()
so.ph.argtypes = [ct.c_char_p,ct.c_int,ct.c_void_p,ct.c_int,ct.c_int,ct.c_int,ct.c_int,ct.c_void_p]
so.ph.restype = None

def phase(E,L,size,b,block,prior):
    out=np.zeros((25,64),dtype=np.uint64)
    so.ph(bytes(E),len(E),L.ctypes.data,size,b,block,prior,out.ctypes.data)
    return out

A=np.array([(0,0,0),(0,1,1),(1,0,1),(1,1,0),(1,1,1)])
w=np.array([-1,1,1,1,-2])
I=np.array([[(m>>i)&1 for i in range(5)] for m in range(1,31)])
grid=list(it.product(range(5),repeat=2))
pts=np.array([(*A[i],*A[j]) for i,j in grid])
rad=4**np.arange(6)
# Check native backward shifts, lengths, intersections and within-block choices
# against an explicit calculation on all 4096 starting residues.
rg=np.random.default_rng(330018)
toy=rg.random((25,4096))<0.24
packed=np.packbits(toy,axis=1,bitorder="little").view(np.uint64)
digits=(np.arange(4096)[:,None]//rad)%4
for z in range(25):
    zz=(7*z+3)%25
    opt=[]
    for p in (z,zz):
        v=toy[:21].copy()
        for y in (1,2):
            idx=((digits+y*pts[p])%4)@rad
            v |= toy[y:21+y][:,idx]
        opt.append(v)
    ans=phase([z,zz],packed,1,2,2,20)
    assert np.array_equal(np.unpackbits(ans[:21].view(np.uint8),axis=1,bitorder="little"),opt[0]&opt[1])

from functools import lru_cache
@lru_cache(maxsize=1024)
def margins(degs):
    cap=np.array(degs)*3
    out=[[] for _ in range(25)]
    for h in range(4):
        for v in it.product(*(range(int(d),int(c)+1,4) for d,c in zip(h*w%4,cap))):
            out[24-sum(v)//4].append(v)
    return [np.array(x,dtype=np.int16).reshape(-1,5) for x in out]

def tables(E):
    basis={}
    deps=[]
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
            deps.append(m)
    masks=np.zeros(1,dtype=np.int32)
    for d in deps: masks=np.concatenate([masks,masks^d])
    bits=((masks[:,None]>>np.arange(18))&1).astype(np.int16)
    sums=bits@pts[E]
    assert not np.any(sums%2)
    ev=np.zeros((25,4096),dtype=np.uint8)
    ev[24-bits.sum(1)//2, (-(sums//2)%4)@rad]=1
    cap=np.zeros((5,5),dtype=np.int16)
    cap.ravel()[E]=3
    full=np.zeros_like(ev)
    cut=I@cap
    Rlist=margins(tuple(cap.sum(1)//3))
    Clist=margins(tuple(cap.sum(0)//3))
    for t,(R,C) in enumerate(zip(Rlist,Clist)):
        if not len(R) or not len(C): continue
        r=(-(R@A//4)%4)@rad[:3]
        c=(-(C@A//4)%4)@rad[:3]
        supply=R@I.T
        demand=np.minimum(cut[None,:,:],C[:,None,:]).sum(2)
        ok=np.ones((len(R),len(C)),dtype=bool)
        for k in range(30): ok &= supply[:,k,None]<=demand[None,:,k]
        x,y=np.nonzero(ok)
        full[t,r[x]+64*c[y]]=1
    assert np.all(ev<=full)
    return tuple(np.packbits(L,axis=1,bitorder="little").view(np.uint64) for L in (ev,full))

def split(E,L,size,b,block,prior):
    P,Q=E[:9],E[9:]
    win=np.full_like(L,np.iinfo(np.uint64).max)
    for s in range(max(0,size-9),min(size,9)+1):
        ways=[]
        for F,n,H,m in [(P,s,Q,size-s),(Q,size-s,P,s)]:
            k=phase(H,L,m,b,block,prior+n*b)
            ways.append(phase(F,k,n,b,block,prior))
        win &= ways[0]|ways[1]
        if not win.any(): break
    return win

def yes(K): return int(K[0,0])&1

def test(E,e,f,h,rng):
    a=33-2*h
    if yes(phase(E,phase(E,e,a,1,1,2*h),h,2,1,0)): return -1
    orders=[E]+[rng.sample(E,len(E)) for _ in range(3)]
    K=[np.zeros_like(f) for _ in range(2)]
    for level,(order,func,block) in enumerate(
            [(orders[0],phase,1),(orders[1],phase,1),(orders[2],phase,2),
             (orders[3],phase,2),(orders[0],split,1),(orders[1],split,1),
             (orders[2],split,2),(orders[3],split,3)],1):
        for j,((n,b),(m,c)) in enumerate([((a,1),(h,2)),((h,2),(a,1))]):
            K[j] |= func(order,f,m,c,block,n*b)
            if yes(K[j]) or (K[j].any() and yes(func(order,K[j],n,b,block,0))): return level
    return 0

def orbits():
    perms=[(0,*p,4) for p in it.permutations([1,2,3])]
    maps=[[1<<(5*(c[j] if s else r[i])+(r[i] if s else c[j])) for i,j in grid]
          for r in perms for c in perms for s in (0,1)]
    seen=set()
    out=[]
    for h in it.combinations(range(25),7):
        code=sum(1<<z for z in h)
        if code in seen: continue
        orb={sum(f[z] for z in h) for f in maps}
        seen.update(orb)
        out.append((code,len(orb)))
    assert len(out)==9552 and len(seen)==480700
    return out

O=orbits()
begin=0
H=Counter()
W=Counter()
lost=[]
for ix in range(begin,len(O)):
    mask,weight=O[ix]
    E=[j for j in range(25) if not(mask>>j&1)]
    e,f=tables(E)
    for h in range(8,13):
        z=test(E,e,f,h,Random(330018+17*mask+h))
        H[h,z]+=1
        W[h,z]+=weight
        if not z: lost.append((ix,mask,h))
    if (ix+1)%1000==0:
        print("through",ix+1,"unresolved",len(lost),"seconds",round(time.monotonic()-start,1),flush=True)
    if time.monotonic()-start>265: break
print("orbit interval",begin,ix+1,"weight",sum(n for _,n in O[begin:ix+1]))
for h in range(8,13):
    print("h",h,"(stage,orbits,labeled)",[(z,H[h,z],W[h,z]) for z in range(-1,9) if H[h,z]])
print("unresolved",lost,flush=True)
tmpdir.cleanup()
```
