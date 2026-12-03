```python
from collections import defaultdict
from functools import lru_cache
from itertools import combinations, product
from math import comb, gcd, lcm
from pathlib import Path
import ctypes, shutil, subprocess, tempfile
import numpy as np
import sympy as sp
from sympy.matrices.normalforms import hermite_normal_form

# Test the integer lattice, separately from positivity. Start with the
# verified global signed base counts of turn 14. Correct the pins and all
# forbidden orbits using integer-valued, globally transposition-null moves.
I = bytes(range(16))
T = tuple(combinations(range(16), 2))

@lru_cache(None)
def parts(n, cap=16):
    if not n:
        return ((),)
    return tuple((a,)+q for a in range(min(n,cap),0,-1)
                 for q in parts(n-a,a))

@lru_cache(None)
def chi(b,p):
    if not p:
        return 1
    return sum((-1)**sum(t<j<a for j in b) *
               chi(tuple(sorted(b[:i]+(t,)+b[i+1:],reverse=True)),p[1:])
               for i,a in enumerate(b) if (t:=a-p[0])>=0 and t not in b)

shapes=[q for q in parts(16) if sum(comb(a,2) for a in q)==sum(i*a for i,a in enumerate(q))]
even=[q for q in parts(16) if len(q)%2==0]
ei={q:i for i,q in enumerate(even)}
chars={}
for q in shapes:
    beta=tuple((q[i] if i<len(q) else 0)+15-i for i in range(16))
    assert chi(beta,(2,)+(1,)*14)==0
    chars.setdefault(tuple(chi(beta,t) for t in even),q)
assert len(chars)==7
V=sp.ones(len(even),1).row_join(sp.Matrix(list(chars)).T)

def swap(g,i,j):
    a=bytearray(g);a[i],a[j]=a[j],a[i]
    return bytes(a)

def cycles(g):
    mask=65535;out=[]
    while mask:
        a=(mask&-mask).bit_length()-1
        j=a;l=0
        while True:
            mask ^= 1<<j
            j=g[j];l+=1
            if j==a:
                break
        out.append(l)
    return tuple(sorted(out,reverse=True))

src=r'''
#include <cstdint>
extern "C" void signs(const uint8_t*g,const int*ends,int m,const uint8_t*dom,
 const uint8_t*row,const uint8_t*ht,int ncol,int*out){
 for(int i=0;i<m;i++){
  int z=0;
  for(int j=(i?ends[i-1]:0);j<ends[i];j++){
   const uint8_t*u=g+16*j;int pos=0,par=0;bool ok=true;
   for(int c=0;c<ncol && ok;c++){
    int h=ht[c];unsigned seen=0;
    for(int l=0;l<h;l++){
     int a=row[u[dom[pos++]]];unsigned bit=1u<<a;
     if(a>=h || (seen&bit)){ok=false;break;}
     par^=__builtin_parity(seen>>a);seen|=bit;
    }
   }
   if(ok)z+=par?-1:1;
  }
  out[i]=z;
 }
}
'''
def independent(A,p=1009):
    piv={};ids=[]
    for j,u in enumerate(A):
        v=np.asarray(u,dtype=np.int64)%p
        for i in sorted(piv):
            if v[i]:
                v=(v-v[i]*piv[i])%p
        nz=np.flatnonzero(v)
        if len(nz):
            i=int(nz[0])
            piv[i]=v*pow(int(v[i]),-1,p)%p
            ids.append(j)
    return ids

def run(mark,signs):
    k=sum(mark);c=bytearray(I);off=0
    for a in mark:
        for i in range(a):
            c[off+i]=off+(i+1)%a
        off+=a
    c=bytes(c)
    rot=[]
    for shifts in product(*(range(a) for a in mark)):
        r=[];off=0
        for a,b in zip(mark,shifts):
            r.extend(off+(i+b)%a for i in range(a));off+=a
        rot.append((r,sorted(range(k),key=r.__getitem__)))
    @lru_cache(None)
    def canon(raw):
        return min(bytes(16*r[raw[i]>>4]+(raw[i]&15) for i in ri)
                   for r,ri in rot)
    def key(g):
        used=(1<<k)-1;raw=bytearray(k)
        for i in range(k):
            j=g[i];l=0
            while j>=k:
                used |= 1<<j;l+=1;j=g[j]
            raw[i]=16*j+l
        mask=65535^used;tail=[]
        while mask:
            a=(mask&-mask).bit_length()-1;j=a;l=0
            while True:
                mask ^= 1<<j
                j=g[j];l+=1
                if j==a:
                    break
            tail.append(l)
        return canon(bytes(raw))+bytes(sorted(tail))
    near={swap(h,i,j) for h in (I,c) for i,j in T}
    local={swap(h,i,j) for h in near for i,j in T}
    groups=defaultdict(list)
    for h in sorted(local):
        groups[key(h)].append(h)
    vs=sorted(groups);rep=[groups[v][0] for v in vs]
    sz=np.array([len(groups[v]) for v in vs],dtype=np.int64)
    ends=np.cumsum(sz).astype(np.int32)
    flat=b''.join(h for v in vs for h in groups[v])
    ix={v:i for i,v in enumerate(sorted(set(map(key,near))))}
    L=np.zeros((len(ix),len(vs)),dtype=np.int64)
    for j,h in enumerate(rep):
        for a,b in T:
            i=ix.get(key(swap(h,a,b)))
            if i is not None:
                L[i,j]+=1
    up=len(vs)-len(independent(L))
    assert up=={5:40,6:74}[k]
    R=sp.Rational
    coeff=([2,0,-R(1,1155),-R(1,231),R(10,189),R(4,77),0,-R(145,33)]
           if k==5 else [1,0,0,0,0,-R(15,28),-R(9,10),-R(7,3)])
    f=V*sp.Matrix(coeff)/120
    target=sp.Matrix([int(h in (I,c)) for h in rep])
    base=sp.Matrix([int(a)*f[ei[cycles(h)]] for a,h in zip(sz,rep)])
    b=coeff[0]*target-base
    assert all(t.is_Integer for t in b) and sp.Matrix(L.tolist())*b==sp.zeros(L.shape[0],1)

    rng=np.random.default_rng(20261203+k)
    out=np.empty(len(vs),dtype=np.int32)
    cols=[]
    # Randomized generation, deterministic exact integer outputs. At each
    # checkpoint the HNF index is a proven upper bound on the needed factor.
    H=None;rr=None;prev=0
    for j in range(1350):
        shape=shapes[j%len(shapes)]
        ht=bytes(sum(a>i for a in shape) for i in range(shape[0]))
        dom=bytes(rng.permutation(16).astype(np.uint8))
        h=rep[int(rng.integers(len(rep)))] if j%4 else (I,c)[(j//4)%2]
        row=bytearray(16);a=0
        for d in ht:
            for i in range(d):
                row[h[dom[a]]]=i;a+=1
        signs(flat,ends.ctypes.data,len(vs),dom,bytes(row),ht,len(ht),out.ctypes.data)
        assert np.all(L@out==0)
        cols.append(out.copy())
        if j+1 not in (100,200,400,800,1350):
            continue
        U=np.stack(cols,axis=1)
        if H is None:
            rr=independent(U)
            if len(rr)!=up:
                print("branch",k,"samples",j+1,"rank",len(rr),"of",up,flush=True)
                continue
            jj=independent(U[rr,:].T)
            assert len(jj)==len(rr)
            minor=sp.Matrix(U[np.ix_(rr,jj)].tolist())
            H=hermite_normal_form(minor)
        Z=sp.Matrix(U[rr,prev:].tolist())
        # Incrementally add columns to a full-rank lattice. If t=H^-1 v
        # has denominator d, adjoining v reduces the index exactly by d.
        Hinv=H.inv(method="DM")
        for v in range(Z.cols):
            t=Hinv*Z[:,v]
            dd=lcm(*(int(x.q) for x in t))
            if dd>1:
                old=prod_diag=sp.prod(H[i,i] for i in range(up))
                H=hermite_normal_form(H.row_join(Z[:,v]),D=int(old//dd))
                assert sp.prod(H[i,i] for i in range(up))*dd==old
                Hinv=H.inv(method="DM")
        prev=j+1
        t=Hinv*b[rr,:]
        mul=lcm(*(int(x.q) for x in t))
        assert H*(mul*t)==mul*b[rr,:] and all(x.is_Integer for x in mul*t)
        # Equality in the retained coordinates implies equality on every
        # constrained orbit, since both sides are in ker L, of rank up.
        print("branch",mark,"samples",j+1,"projected lattice index",
              sp.prod(H[i,i] for i in range(up)),"base multiplicity",coeff[0],
              "exact least correction multiplier for this sample",mul,
              "global pinned signed integer multiplicity",coeff[0]*mul,flush=True)
        if mul==1:
            break

with tempfile.TemporaryDirectory(dir=".") as name:
    d=Path(name).resolve()
    (d/"t.cpp").write_text(src)
    subprocess.run([shutil.which("g++") or "clang++","-O3","-shared","-fPIC",
                    str(d/"t.cpp"),"-o",str(d/"t.so")],check=True)
    lib=ctypes.CDLL(str(d/"t.so"))
    lib.signs.argtypes=[ctypes.c_char_p,ctypes.c_void_p,ctypes.c_int,
                        ctypes.c_char_p,ctypes.c_char_p,ctypes.c_char_p,
                        ctypes.c_int,ctypes.c_void_p]
    lib.signs.restype=None
    for mark in [(5,),(4,2)]:
        run(mark,lib.signs)
```
