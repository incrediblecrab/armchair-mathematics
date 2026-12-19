```python
from collections import Counter, defaultdict
from functools import lru_cache
from itertools import combinations, permutations, product
from math import comb, factorial, gcd, prod
from pathlib import Path
import ctypes, shutil, subprocess, tempfile
import numpy as np
import sympy as sp
from sympy.matrices.normalforms import hermite_normal_form

# Include signed bases about odd as well as even anchors. If a class density
# has integral counts on S_(16-k)-orbits, translating its anchor within
# the marked letters preserves that property. Summing counts to H-orbits
# then costs NO multiplicity, even when the anchor is not H-fixed.
I=bytes(range(16))
T=tuple(combinations(range(16),2))
pr=(0,2,3,5,7,11,13,17,19,23,29,31,37,41,43,47,53)

@lru_cache(None)
def parts(n,cap=16):
    if not n:
        return ((),)
    return tuple((a,)+q for a in range(min(n,cap),0,-1) for q in parts(n-a,a))

@lru_cache(None)
def chi(b,p):
    if not p:
        return 1
    return sum((-1)**sum(t<j<a for j in b) *
               chi(tuple(sorted(b[:i]+(t,)+b[i+1:],reverse=True)),p[1:])
               for i,a in enumerate(b) if (t:=a-p[0])>=0 and t not in b)

def parity(q):
    return sum(a>b for i,a in enumerate(q) for b in q[i+1:])%2

shapes=[q for q in parts(16) if sum(comb(a,2) for a in q)==sum(i*a for i,a in enumerate(q))]
ps=[[q for q in parts(16) if len(q)%2==p] for p in (0,1)]
char=[{},{}]
for q in shapes:
    b=tuple((q[i] if i<len(q) else 0)+15-i for i in range(16))
    assert chi(b,(2,)+(1,)*14)==0
    for p in (0,1):
        col=tuple(chi(b,u) for u in ps[p])
        if any(col) and tuple(-t for t in col) not in char[p]:
            char[p].setdefault(col,q)
V=[sp.ones(len(ps[p]),1).row_join(sp.Matrix(list(char[p])).T) for p in (0,1)]
idx=[{prod(pr[a] for a in q):i for i,q in enumerate(P)} for P in ps]

def ext_gcd(q,k):
    # Marked cycles must each receive at least one mark and together
    # provide at least k letters. All other cycles constitute the tail.
    counts=Counter(q); lens=list(counts)
    div=0
    for u in product(*(range(counts[a]+1) for a in lens)):
        if sum(u)<=k<=sum(a*i for a,i in zip(lens,u)):
            z=prod(a**(counts[a]-i)*factorial(counts[a]-i) for a,i in zip(lens,u))
            v,r=divmod(factorial(16-k),z)
            assert not r
            div=gcd(div,v)
    assert div
    return div

def swap(g,i,j):
    a=bytearray(g);a[i],a[j]=a[j],a[i]
    return bytes(a)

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
extern "C" void types(const uint8_t*g,int n,const uint8_t*h,int*out){
 const int pr[]={0,2,3,5,7,11,13,17,19,23,29,31,37,41,43,47,53};
 for(int j=0;j<n;j++,g+=16){
  unsigned rem=65535;int code=1;
  while(rem){
   int a=__builtin_ctz(rem),b=a,l=0;
   do{rem^=1u<<b;b=h[g[b]];l++;}while(a!=b);
   code*=pr[l];
  }
  out[j]=code;
 }
}
'''
def independent(A,p):
    piv={};ids=[]
    for j,u in enumerate(A):
        v=np.array([int(x)%p for x in u],dtype=np.int64)
        for i in sorted(piv):
            if v[i]:
                v=(v-v[i]*piv[i])%p
        nz=np.flatnonzero(v)
        if len(nz):
            i=int(nz[0])
            piv[i]=v*pow(int(v[i]),-1,p)%p
            ids.append(j)
    return ids

def run(mark,lib):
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
                used|=1<<j;l+=1;j=g[j]
            raw[i]=16*j+l
        mask=65535^used;tail=[]
        while mask:
            a=(mask&-mask).bit_length()-1;j=a;l=0
            while True:
                mask^=1<<j;l+=1;j=g[j]
                if j==a:
                    break
            tail.append(l)
        return canon(bytes(raw))+bytes(sorted(tail))
    near={swap(h,i,j) for h in (I,c) for i,j in T}
    groups=defaultdict(list)
    for h in sorted({swap(h,i,j) for h in near for i,j in T}):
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
    target=sp.Matrix([int(h in (I,c)) for h in rep])
    up={5:40,6:74}[k]
    assert len(vs)-len(independent(L,1009))==up

    cols=[];rng=np.random.default_rng(20261203+k)
    out=np.empty(len(vs),dtype=np.int32)
    for j in range(160):
        shape=shapes[j%len(shapes)]
        ht=bytes(sum(a>i for a in shape) for i in range(shape[0]))
        dom=bytes(rng.permutation(16).astype(np.uint8))
        h=rep[int(rng.integers(len(rep)))] if j%4 else (I,c)[(j//4)%2]
        row=bytearray(16);a=0
        for d in ht:
            for i in range(d):
                row[h[dom[a]]]=i;a+=1
        lib.signs(flat,ends.ctypes.data,len(vs),dom,bytes(row),ht,len(ht),out.ctypes.data)
        assert not np.any(L@out)
        cols.append([0,*out.tolist()])
    rr=independent(np.array(cols)[:,1:].T,1009)
    assert len(rr)==up
    rr=[0]+[j+1 for j in rr]
    bases=[]
    for p in (0,1):
        div=[ext_gcd(q,k) for q in ps[p]]
        F=hermite_normal_form((sp.diag(*div)*V[p]).T).T.inv()
        densities=V[p]*F
        mult=120*F[0,:]
        assert all(t.is_Integer for t in sp.diag(*div)*densities)
        assert all(t.is_Integer for t in mult)
        bases.append((densities,mult))
        print("branch",mark,"anchor parity",p,"unconstrained signed minimum",
              gcd(*(int(t) for t in mult)),flush=True)

    raw=np.empty(len(flat)//16,dtype=np.int32)
    starts=np.r_[0,ends[:-1]]
    def add_family(h,den,mult):
        p=parity(h);ih=bytes(sorted(range(k),key=h.__getitem__))+I[k:]
        lib.types(flat,len(raw),ih,raw.ctypes.data)
        # Exact histogram of relative cycle types on each complete local H-orbit.
        which=np.zeros(65537,dtype=np.int32)
        for code,i in idx[p].items():
            which[code]=i
        labels=which[raw]
        hist=np.zeros((len(vs),len(ps[p])),dtype=np.int64)
        for i,(a,b) in enumerate(zip(starts,ends)):
            hist[i,:]=np.bincount(labels[a:b],minlength=len(ps[p]))
        X=sp.Matrix(hist.tolist())*den-target*mult
        assert all(t.is_Integer for t in X)
        assert sp.Matrix(L.tolist())*X==sp.zeros(L.shape[0],X.cols)
        for j in range(X.cols):
            cols.append([int(mult[j]),*(int(a) for a in X[:,j])])

    for h in permutations(range(k)):
        if min(tuple(r[h[j]] for j in ri) for r,ri in rot)==h:
            add_family(h,*bases[parity(h)])

    # Include the stronger, already verified H-integral radial base at all
    # H-fixed even anchors (turn 14), if not already in this lattice.
    R=sp.Rational
    coeff=([2,0,-R(1,1155),-R(1,231),R(10,189),R(4,77),0,-R(145,33)]
           if k==5 else [1,0,0,0,0,-R(15,28),-R(9,10),-R(7,3)])
    for h,_ in rot:
        if not parity(h):
            add_family(h,V[0]*sp.Matrix(coeff)/120,sp.Matrix([[coeff[0]]]))

    A=np.array(cols,dtype=object)[:,rr].T
    # A gcd of full-size minors is a valid, usually SMALL, determinant
    # multiple for modular HNF. No large symbolic rank computation.
    D=0
    for seed in range(5):
        jj=np.random.default_rng(seed).permutation(A.shape[1])
        jj=jj[independent(A[:,jj].T,1009)]
        assert len(jj)==up+1
        v=abs(int(sp.Matrix(A[:,jj].tolist()).to_DM().det()))
        assert v
        D=gcd(D,v)
        if D<100:
            break
    H=hermite_normal_form(sp.Matrix(A.tolist()),D=D)
    m=int(H[0,0])
    assert list(H[:,0])==[m]+[0]*up
    print("branch",mark,"global construction columns",len(cols),
          "projected lattice determinant",prod(int(H[i,i]) for i in range(up+1)),
          "least pinned SIGNED INTEGER multiplicity IN THIS FAMILY:",m,flush=True)
    if m==1:
        print("No linear congruence can disprove the full pinned system in this branch;"
              " nonnegative upper-bounded integer counts are still unverified.",flush=True)

with tempfile.TemporaryDirectory(dir=".") as name:
    d=Path(name).resolve()
    (d/"t.cpp").write_text(src)
    subprocess.run([shutil.which("g++") or "clang++","-O3","-shared","-fPIC",
                    str(d/"t.cpp"),"-o",str(d/"t.so")],check=True)
    lib=ctypes.CDLL(str(d/"t.so"))
    lib.signs.argtypes=[ctypes.c_char_p,ctypes.c_void_p,ctypes.c_int,
                        ctypes.c_char_p,ctypes.c_char_p,ctypes.c_char_p,
                        ctypes.c_int,ctypes.c_void_p]
    lib.types.argtypes=[ctypes.c_char_p,ctypes.c_int,ctypes.c_char_p,ctypes.c_void_p]
    lib.signs.restype=lib.types.restype=None
    for mark in [(4,2),(5,)]:
        run(mark,lib)
```
