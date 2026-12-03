```python
from collections import defaultdict
from functools import lru_cache
from itertools import permutations, combinations, product
from pathlib import Path
from math import lcm
import ctypes, shutil, subprocess, tempfile
import numpy as np
import sympy as sp
from scipy.optimize import linprog

# Use every marked-support translate of every radial kernel character,
# with independent coefficients up to the exact symmetries of the two pins.
# Optimize nonnegative densities, not merely signed interpolation.
I = bytes(range(16))
T = tuple(combinations(range(16),2))
pr = (0,2,3,5,7,11,13,17,19,23,29,31,37,41,43,47,53)

@lru_cache(None)
def parts(n,cap=16):
    if not n:
        return ((),)
    return tuple((j,)+p for j in range(min(n,cap),0,-1) for p in parts(n-j,j))

@lru_cache(None)
def chi(b,p):
    if not p:
        return 1
    return sum((-1)**sum(t<z<a for z in b) *
               chi(tuple(sorted(b[:i]+(t,)+b[i+1:],reverse=True)),p[1:])
               for i,a in enumerate(b) if (t:=a-p[0])>=0 and t not in b)

def parity(g):
    return sum(a>b for i,a in enumerate(g) for b in g[i+1:])%2

P=parts(16)
ps=[[q for q in P if (16-len(q))%2==s] for s in (0,1)]
char=[{},{}]
for p in P:
    b=tuple((p[i] if i<len(p) else 0)+15-i for i in range(16))
    if chi(b,(2,)+(1,)*14):
        continue
    for s in (0,1):
        v=tuple(chi(b,q) for q in ps[s])
        if any(v) and tuple(-t for t in v) not in char[s]:
            char[s].setdefault(v,p)
assert list(map(len,char))==[7,2]
tab=np.zeros((65537,7),dtype=np.int32)
for s in (0,1):
    for i,q in enumerate(ps[s]):
        code=int(np.prod([pr[d] for d in q],dtype=np.int64))
        tab[code,:len(char[s])]=[v[i] for v in char[s]]

src=r'''
#include <cstdint>
extern "C" void fill(const uint8_t*g,int ng,const uint8_t*h,int nh,
 const int* offsets,const int* dims,const int*tab,int*mat,int width){
 const int prime[]={0,2,3,5,7,11,13,17,19,23,29,31,37,41,43,47,53};
 for(int i=0;i<ng;i++,g+=16,mat+=width){
   for(int j=0;j<nh;j++){
     const uint8_t*u=h+16*j;
     unsigned left=65535;int code=1;
     while(left){
       int a=__builtin_ctz(left),b=a,l=0;
       do{left^=1u<<b;b=u[g[b]];l++;}while(a!=b);
       code*=prime[l];
     }
     int*out=mat+offsets[j];const int*x=tab+7*code;
     for(int t=0;t<dims[j];t++)out[t]+=x[t];
   }
 }
}
'''
def swap(g,i,j):
    a=bytearray(g);a[i],a[j]=a[j],a[i]
    return bytes(a)

def run(cycles,fill):
    k=sum(map(len,cycles))
    c=bytearray(I)
    for cyc in cycles:
        for i,a in enumerate(cyc):
            c[a]=cyc[(i+1)%len(cyc)]
    c=bytes(c)
    rots=[]
    for shifts in product(*(range(len(cyc)) for cyc in cycles)):
        r=list(range(k))
        for cyc,s in zip(cycles,shifts):
            for i,a in enumerate(cyc):
                r[a]=cyc[(i+s)%len(cyc)]
        rots.append((r,sorted(range(k),key=r.__getitem__)))

    def anchors(h):
        inv=sorted(range(k),key=h.__getitem__)
        # h -> c h^-1 in ordinary array composition, exchanging the pins.
        hc=tuple(c[inv[j]] for j in range(k))
        return {tuple(r[q[i]] for i in ri) for q in (h,hc) for r,ri in rots}
    hs=[];offs=[];dims=[];width=0
    for h in permutations(range(k)):
        orb=anchors(h)
        if min(orb)!=h:
            continue
        dim=len(char[parity(h)])
        for u in sorted(orb):
            hs.append(bytes(sorted(range(k),key=u.__getitem__))+I[k:])
            offs.append(width);dims.append(dim)
        width+=dim
    assert len(set(hs))==len(hs)==(120 if k==5 else 720)
    H=b''.join(hs)
    offs=np.array(offs,dtype=np.int32)
    dims=np.array(dims,dtype=np.int32)
    def matrix(gs):
        M=np.zeros((len(gs),width),dtype=np.int32)
        fill(b''.join(gs),len(gs),H,len(hs),offs.ctypes.data,dims.ctypes.data,
             tab.ctypes.data,M.ctypes.data,width)
        return M

    @lru_cache(None)
    def canon(raw):
        return min(bytes(16*r[raw[i]>>4]+(raw[i]&15) for i in ri)
                   for r,ri in rots)
    def key(g):
        used=(1<<k)-1
        raw=bytearray(k)
        for i in range(k):
            j=g[i];d=0
            while j>=k:
                used|=1<<j
                j=g[j];d+=1
            raw[i]=16*j+d
        un=65535^used
        ext=[]
        while un:
            i=(un&-un).bit_length()-1;j=i;d=0
            while True:
                un^=1<<j;j=g[j];d+=1
                if i==j:
                    break
            ext.append(d)
        return canon(bytes(raw))+bytes(sorted(ext,reverse=True))
    def decode(v):
        g=bytearray(I);j=k
        for i,b in enumerate(v[:k]):
            a=i
            for _ in range(b&15):
                g[a]=j;a=j;j+=1
            g[a]=b>>4
        for h in v[k:]:
            for i in range(h):
                g[j+i]=j+(i+1)%h
            j+=h
        assert j==16
        return bytes(g)

    near={swap(pin,i,j) for pin in (I,c) for i,j in T}
    local=sorted({key(swap(g,i,j)) for g in near for i,j in T})
    M=matrix([decode(v) for v in local])
    pin=M[local.index(key(I))]
    assert np.array_equal(pin,M[local.index(key(c))])
    pin=pin.astype(np.int64)
    def opt(M):
        G=np.vstack((-M,M))
        h=np.repeat(np.array([1.,119.]),len(M))
        # Nonzero column rescaling improves the conditioning of facial LPs.
        sc=np.maximum(1,np.max(np.abs(G),axis=0))
        res=linprog(-pin/sc,A_ub=G/sc,b_ub=h,
                    bounds=[(None,None)]*width,method='highs-ds')
        assert res.success,res.message
        return res,res.x/sc,G,h
    def exact_upper(res,G,h):
        J=np.flatnonzero(-res.ineqlin.marginals>1e-10)
        C=sp.Matrix(G[J,:].T.tolist())
        y,params=C.gauss_jordan_solve(sp.Matrix(pin.tolist()))
        if params.rows:
            y=y.subs({t:0 for t in params})
        assert all(t>=0 for t in y)
        return (1+sum(int(h[j])*a for j,a in zip(J,y)))/120,len(J)
    res,v,G,h=opt(M)
    print("branch",k,"anchor coefficients",width,"local constraints",len(M),
          "local optimum density",(1+pin@v)/120,flush=True)
    if pin@v<118.999999:
        print("EXACT local-row upper bound for all marked-anchor translates:",
              exact_upper(res,G,h),flush=True)
        return
    if k==6:
        print("Local system reaches both pins; global bounds not yet tested.",flush=True)
        return

    @lru_cache(None)
    def gaps(m,s):
        if s==1:
            return ((m,),)
        return tuple((a,)+d for a in range(m+1) for d in gaps(m-a,s-1))
    keys=[]
    for perm in permutations(range(k)):
        pp=parity(perm)
        for m in range(17-k):
            tails=[bytes(p) for p in parts(16-k-m) if (pp+m+sum(p)-len(p))%2==0]
            for d in gaps(m,k):
                raw=bytes(16*i+j for i,j in zip(perm,d))
                if raw==canon(raw):
                    keys.extend(raw+t for t in tails)
    assert len(keys)==148016
    allM=np.empty((len(keys),width),dtype=np.int32)
    for a in range(0,len(keys),4096):
        allM[a:a+4096]=matrix([decode(x) for x in keys[a:a+4096]])
    print("full branch-5 evaluation matrix",allM.shape,flush=True)
    # Constraint generation only changes the LP used to find candidates.
    # An upper bound uses a checked exact dual; feasibility is never
    # inferred from a floating-point solution.
    for step in range(55):
        value=allM@v
        viol=np.maximum(-1-value,value-119)
        if max(viol)<2e-6:
            # Recover a rational basic solution; HiGHS' nonbasic free
            # coordinates are zero in the returned basic solution.
            nz=np.flatnonzero(np.abs(v)>1e-9)
            active=np.flatnonzero((abs(value+1)<2e-6)|(abs(value-119)<2e-6))
            S=sp.Matrix(allM[active][:,nz].tolist())
            ii=S.T.rref()[1]
            A=S[list(ii),:]
            b=sp.Matrix([119 if value[active[j]]>0 else -1 for j in ii])
            z,params=A.gauss_jordan_solve(b)
            if params.rows:
                z=z.subs({t:0 for t in params})
            den=lcm(*(int(t.q) for t in z))
            w=np.array([int(t*den) for t in z],dtype=object)
            # Use small chunks to avoid materializing a large object array.
            extrema=[]
            for a in range(0,len(keys),4096):
                y=allM[a:a+4096,nz].astype(object)@w
                extrema.append((min(y),max(y)))
            pinfrac=sp.Rational(den+pin[nz].astype(object)@w,120*den)
            if min(t[0] for t in extrema)>=-den and max(t[1] for t in extrema)<=119*den:
                print("EXACT global bounded density witness, common pin",pinfrac,
                      "denominator",den,"nonzero coefficients",
                      list(zip(nz.tolist(),w.tolist())),flush=True)
            else:
                print("Exact recovery did not verify; no feasibility claim.",flush=True)
            break
        bad=np.flatnonzero(viol>1e-7)
        ids=bad[np.argsort(viol[bad])[-min(40,len(bad)):]]
        M=np.vstack((M,allM[ids]))
        res,v,G,h=opt(M)
        if pin@v<118.999999:
            print("EXACT upper bound from global rows for this family:",
                  exact_upper(res,G,h),"iteration",step+1,flush=True)
            break
    else:
        print("Constraint generation limit; no full-system conclusion.",flush=True)

with tempfile.TemporaryDirectory(dir=".") as name:
    d=Path(name).resolve()
    (d/"t.cpp").write_text(src)
    subprocess.run([shutil.which("g++") or "clang++","-O3","-shared","-fPIC",
                    str(d/"t.cpp"),"-o",str(d/"t.so")],check=True)
    lib=ctypes.CDLL(str(d/"t.so"))
    lib.fill.argtypes=[ctypes.c_char_p,ctypes.c_int,ctypes.c_char_p,ctypes.c_int,
                       ctypes.c_void_p,ctypes.c_void_p,ctypes.c_void_p,
                       ctypes.c_void_p,ctypes.c_int]
    lib.fill.restype=None
    for cycles in [((0,1,2,3,4),),((0,1,2,3),(4,5))]:
        run(cycles,lib.fill)
```
