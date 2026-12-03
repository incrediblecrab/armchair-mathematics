```python
from collections import Counter
from functools import lru_cache
from itertools import permutations, product
from math import factorial, prod, lcm
from pathlib import Path
import ctypes, shutil, subprocess, tempfile, time
import numpy as np
import sympy as sp
from scipy.optimize import linprog

# Couple the previously separate global bounds and integrality tests.
# Seek ONE full bounded rational solution per branch in which every small
# even orbit already has an integer count (zero except at the pins).
# Do not assume that a general tiling must have this extra zero pattern.
start = time.monotonic()

@lru_cache(None)
def parts(n, cap=16):
    if not n:
        return ((),)
    return tuple((a,)+q for a in range(min(n,cap),0,-1)
                 for q in parts(n-a,a))

@lru_cache(None)
def gaps(n,k):
    if k==1:
        return ((n,),)
    return tuple((a,)+q for a in range(n+1) for q in gaps(n-a,k-1))

@lru_cache(None)
def chi(b,p):
    if not p:
        return 1
    return sum((-1)**sum(t<j<a for j in b) *
               chi(tuple(sorted(b[:i]+(t,)+b[i+1:],reverse=True)),p[1:])
               for i,a in enumerate(b) if (t:=a-p[0])>=0 and t not in b)

def parity(q):
    return sum(a>b for i,a in enumerate(q) for b in q[i+1:])%2

def inverse(q):
    return tuple(sorted(range(len(q)),key=q.__getitem__))

def cycles(q):
    remaining=set(range(len(q)))
    out=[]
    while remaining:
        a=min(remaining); m=0
        while a in remaining:
            remaining.remove(a);m|=1<<a;a=q[a]
        out.append(m)
    return tuple(sorted(out))

pr=(0,2,3,5,7,11,13,17,19,23,29,31,37,41,43,47,53)
ps=[[q for q in parts(16) if len(q)%2==p] for p in (0,1)]
char=[{},{}]
for q in parts(16):
    b=tuple((q[i] if i<len(q) else 0)+15-i for i in range(16))
    if chi(b,(2,)+(1,)*14):
        continue
    for p in (0,1):
        col=tuple(chi(b,u) for u in ps[p])
        if any(col) and tuple(-t for t in col) not in char[p]:
            char[p].setdefault(col,q)
assert list(map(len,char))==[7,2]
tab=np.zeros((65537,7),dtype=np.int32)
for p in (0,1):
    for i,q in enumerate(ps[p]):
        tab[prod(pr[a] for a in q),:len(char[p])]=[v[i] for v in char[p]]

@lru_cache(None)
def centralizer(t):
    return prod(a**u*factorial(u) for a,u in Counter(t).items())

def independent(A,p=1009):
    piv={};ids=[]
    for j,row in enumerate(A):
        v=np.asarray(row,dtype=np.int64)%p
        for i in sorted(piv):
            if v[i]:
                v=(v-v[i]*piv[i])%p
        hits=np.flatnonzero(v)
        if len(hits):
            i=int(hits[0]);piv[i]=v*pow(int(v[i]),-1,p)%p
            ids.append(j)
    return ids

src=r'''
#include <cstdint>
extern "C" void fill(int n,int k,int w,int nh,const int*s,const uint8_t*g,
 const int*t,const uint8_t*mid,const uint8_t*mt,const int*off,const int*dim,
 const int*tab,int*mat){
 const int pr[]={0,2,3,5,7,11,13,17,19,23,29,31,37,41,43,47,53};
 for(int i=0;i<n;i++,g+=k,mat+=w){
  int len[64]={}, pc[64];for(int m=1;m<(1<<k);m++){
    len[m]=len[m&(m-1)]+1+g[__builtin_ctz(m)];pc[m]=pr[len[m]];
  }
  const uint8_t*id=mid+nh*s[i];int cache[203]={};
  for(int j=0;j<nh;j++){
   int m=id[j],z=cache[m];
   if(!z){
    z=t[i];const uint8_t*v=mt+7*m;while(*v)z*=pc[*v++];cache[m]=z;
   }
   for(int a=0;a<dim[j];a++)mat[off[j]+a]+=tab[7*z+a];
  }
 }
}
'''

def run(mark,lib,d):
    k=sum(mark); ext=16-k
    shifts=list(product(*(range(a) for a in mark)))
    def rotation(sh):
        r=[];o=0
        for a,b in zip(mark,sh):
            r.extend(o+(j+b)%a for j in range(a));o+=a
        return tuple(r)
    c=rotation((1,)*len(mark))
    rots=[(r,inverse(r)) for r in map(rotation,shifts)]
    def conj(h,r,ri):
        return tuple(r[h[j]] for j in ri)
    P=list(permutations(range(k)))
    allm=sorted(set(map(cycles,P)))
    mt=np.zeros((len(allm),7),dtype=np.uint8)
    for i,ms in enumerate(allm):
        mt[i,:len(ms)]=ms
    mi={v:i for i,v in enumerate(allm)}
    hs=[];offs=[];dims=[];width=0
    for h in P:
        other=tuple(c[j] for j in inverse(h))
        orbit=sorted({conj(a,r,ri) for a in (h,other) for r,ri in rots})
        if orbit[0]==h:
            dim=len(char[parity(h)])
            for a in orbit:
                hs.append(inverse(a));offs.append(width);dims.append(dim)
            width+=dim
    assert len(set(hs))==len(hs)==factorial(k)
    offs=np.array(offs,dtype=np.int32);dims=np.array(dims,dtype=np.int32)
    mid=np.array([[mi[cycles(tuple(h[j] for j in q))] for h in hs] for q in P],
                 dtype=np.uint8)
    ss=[];gg=[];tt=[];sz=[];flag=[]
    for j,q in enumerate(P):
        images=[conj(q,r,ri) for r,ri in rots]
        if min(images)!=q:
            continue
        st=[ri for (r,ri),h in zip(rots,images) if h==q]
        qp=parity(q)
        for m in range(ext+1):
            tails=[(prod(pr[a] for a in t),centralizer(t),t.count(1))
                   for t in parts(ext-m) if (qp+m+sum(t)-len(t))%2==0]
            for gap in gaps(m,k):
                vs=[tuple(gap[i] for i in ri) for ri in st]
                if min(vs)!=gap:
                    continue
                stab=vs.count(gap)
                fix=max(sum(not gap[i] and q[i]==a[i] for i in range(k))
                        for a in (tuple(range(k)),c))
                for code,z,one in tails:
                    dist=16-one-fix
                    ss.append(j);gg.append(gap);tt.append(code)
                    sz.append(len(rots)*factorial(ext)//(stab*z))
                    flag.append(1 if dist==0 else -1 if dist<5 else 0)
    s=np.array(ss,dtype=np.int32);g=np.array(gg,dtype=np.uint8)
    t=np.array(tt,dtype=np.int32);sz=np.array(sz,dtype=np.int64)
    fl=np.array(flag,dtype=np.int8);n=len(s)
    del ss,gg,tt,flag
    assert (n,int(sz.sum()),sum(fl==1))==({5:148016,6:778870}[k],factorial(16)//2,2)
    print("branch",mark,"small-orbit size histogram",
          sorted(Counter(map(int,sz[sz<=120])).items()),flush=True)
    path=d/f"features-{k}"
    M=np.memmap(path,dtype=np.int32,mode="w+",shape=(n,width))
    for lo in range(0,n,8192):
        chunk=M[lo:lo+8192];chunk.fill(0)
        lib.fill(len(chunk),k,width,len(hs),s[lo:].ctypes.data,g[lo:].ctypes.data,
                 t[lo:].ctypes.data,mid.ctypes.data,mt.ctypes.data,offs.ctypes.data,
                 dims.ctypes.data,tab.ctypes.data,chunk.ctypes.data)
    rng=np.random.default_rng(20261203+k)
    for cut in ([110,55,54,1] if k==5 else [44,19,9,1]):
        if time.monotonic()-start>265:
            print("time budget before cutoff",cut,flush=True)
            break
        constrained=(fl!=0)|(sz<=cut)
        loc=np.flatnonzero(constrained)
        ordinary=np.flatnonzero(~constrained)
        target=np.where(fl[loc]==1,119,-1)
        L=M[loc]
        rr=independent(L)
        rankaug=len(independent(np.column_stack((L,target))))
        print(" cutoff",cut,"small orbits",int(sum(sz<=cut)),"constrained",len(loc),
              "local ranks mod 1009",len(rr),rankaug,flush=True)
        if rankaug!=len(rr):
            continue
        sc=np.maximum(1,np.max(np.abs(L),axis=0)).astype(float)
        E=L[rr]/sc
        E=np.hstack((E,-E))
        use=rng.choice(ordinary,650,replace=False)
        margin=0.001
        for step in range(36):
            if time.monotonic()-start>270:
                break
            Z=M[use]/sc
            Z=np.hstack((Z,-Z))
            res=linprog(np.ones(2*width),A_ub=np.vstack((-Z,Z)),
                        b_ub=np.repeat([1-margin,119-margin],len(use)),
                        A_eq=E,b_eq=target[rr],bounds=(0,None),method="highs-ds",
                        options={"time_limit":12})
            if not res.success:
                print("  no candidate from search:",res.message,flush=True)
                break
            v=(res.x[:width]-res.x[width:])/sc
            values=np.empty(n)
            for a in range(0,n,8192):
                values[a:a+8192]=np.einsum("ij,j->i",M[a:a+8192],v)
            val=values[ordinary]
            violation=np.maximum(-1+margin-val,val-119+margin)
            bad=np.flatnonzero(violation>2e-7)
            if len(bad):
                take=bad[np.argsort(violation[bad])[-min(65,len(bad)):]]
                use=np.unique(np.r_[use,ordinary[take],
                                    ordinary[rng.choice(bad,min(35,len(bad)),replace=False)]])
                continue
            nz=np.flatnonzero(np.abs(v)>1e-14)
            q=L[:,nz]; ii=independent(q); jj=independent(q[ii].T)
            assert len(ii)==len(jj)
            w=[sp.Rational(round(v[j]*10**14),10**14) for j in nz]
            b=sp.Matrix([int(target[j]) for j in ii])
            for j in range(len(nz)):
                if j not in jj:
                    b-=sp.Matrix(q[ii,j].tolist())*w[j]
            sol=sp.Matrix(q[np.ix_(ii,jj)].tolist()).inv(method="DM")*b
            for j,x in zip(jj,sol):
                w[j]=x
            den=lcm(*(int(x.q) for x in w))
            z=np.array([int(x*den) for x in w],dtype=object)
            assert np.array_equal(q.astype(object)@z,target.astype(object)*den)
            mn=120*den; mx=-den
            for a in range(0,len(ordinary),4096):
                ids=ordinary[a:a+4096]
                y=M[ids[:,None],nz].astype(object)@z
                mn=min(mn,min(y));mx=max(mx,max(y))
            if mn>=-den and mx<=119*den:
                # The actual count is |O|*(den+M[O] z)/(120*den).
                # These densities have T-sum one by the character identity.
                print(" EXACT full bounded witness; all orbit counts of size <=",cut,
                      "integral; smallest orbit not fixed",int(min(sz[ordinary])),
                      "additional integral-zero orbits",int(sum((sz<=cut)&(fl==0))),
                      "ordinary density range",sp.Rational(den+mn,120*den),
                      sp.Rational(den+mx,120*den),"cut rounds",step,flush=True)
                del M
                path.unlink()
                return
            print("  rounded candidate failed exact global bounds",flush=True)
            break
    del M
    path.unlink()

with tempfile.TemporaryDirectory(dir=".") as name:
    d=Path(name).resolve()
    (d/"t.cpp").write_text(src)
    subprocess.run([shutil.which("g++") or "clang++","-O3","-shared","-fPIC",
                    str(d/"t.cpp"),"-o",str(d/"t.so")],check=True)
    lib=ctypes.CDLL(str(d/"t.so"))
    lib.fill.argtypes=[ctypes.c_int]*4+[ctypes.c_void_p]*9
    lib.fill.restype=None
    for mark in [(5,),(4,2)]:
        run(mark,lib,d)
```
