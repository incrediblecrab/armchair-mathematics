```python
from collections import Counter
from functools import lru_cache
from itertools import permutations
from math import lcm, prod
from pathlib import Path
import ctypes, shutil, subprocess, tempfile
import numpy as np
import sympy as sp
from scipy.optimize import linprog

# Full (4,2) branch. Avoid symbolic rank searches: modularly independent
# equalities suffice for candidate generation; check EVERY original equality
# and EVERY orbit bound exactly before accepting a candidate.
C = (1,2,3,0,5,4)
P6 = list(permutations(range(6)))
pid = {q:i for i,q in enumerate(P6)}
rot = [tuple([(i+a)%4 for i in range(4)]+[4+b,5-b])
       for a in range(4) for b in range(2)]

def inv(q):
    return tuple(sorted(range(len(q)),key=q.__getitem__))
def conj(q,r):
    return tuple(r[q[i]] for i in inv(r))
def orbit(q):
    cq = tuple(C[i] for i in inv(q))
    return sorted({conj(h,r) for h in (q,cq) for r in rot})
def parity(q):
    return sum(a>b for i,a in enumerate(q) for b in q[i+1:])%2

@lru_cache(None)
def parts(n,cap=16):
    if not n:
        return ((),)
    return tuple((a,)+q for a in range(min(n,cap),0,-1) for q in parts(n-a,a))

@lru_cache(None)
def chi(b,p):
    if not p:
        return 1
    return sum((-1)**sum(t<z<a for z in b) *
               chi(tuple(sorted(b[:i]+(t,)+b[i+1:],reverse=True)),p[1:])
               for i,a in enumerate(b) if (t:=a-p[0])>=0 and t not in b)

prime=(0,2,3,5,7,11,13,17,19,23,29,31,37,41,43,47,53)
ps=[[q for q in parts(16) if len(q)%2==s] for s in (0,1)]
char=[{},{}]
for p in parts(16):
    b=tuple((p[i] if i<len(p) else 0)+15-i for i in range(16))
    if chi(b,(2,)+(1,)*14):
        continue
    for s in (0,1):
        col=tuple(chi(b,q) for q in ps[s])
        if any(col) and tuple(-t for t in col) not in char[s]:
            char[s].setdefault(col,p)
tab=np.zeros((65537,7),dtype=np.int32)
for s in (0,1):
    for i,q in enumerate(ps[s]):
        tab[prod(prime[a] for a in q),:len(char[s])]=[v[i] for v in char[s]]

# A row is (marked permutation sigma, six gap lengths, exterior type).
# For a marked anchor h, the marked cycles of g h^{-1} are those of
# h^{-1} sigma. A cycle on mask m has length sum_{i in m}(1+gap[i]).
# Precompute the at most Bell(6)=203 distinct partitions into masks.
def masks(q):
    used=set()
    out=[]
    for i in range(6):
        if i not in used:
            j=i; mask=0
            while j not in used:
                mask|=1<<j;used.add(j);j=q[j]
            out.append(mask)
    return tuple(sorted(out))
masks6=sorted(set(map(masks,P6)))
mid={q:i for i,q in enumerate(masks6)}
masktab=np.zeros((len(masks6),7),dtype=np.uint8)
for i,q in enumerate(masks6):
    masktab[i,:len(q)]=q
assert len(masks6)==203

@lru_cache(None)
def gaps(n,k):
    if k==1:
        return ((n,),)
    return tuple((i,)+d for i in range(n+1) for d in gaps(n-i,k-1))
def rows():
    ss=[];gg=[];tt=[];flags=[]
    for q in P6:
        if min(conj(q,r) for r in rot)!=q:
            continue
        stabilizers=[inv(r) for r in rot if conj(q,r)==q]
        qp=parity(q)
        for n in range(11):
            tails=[(prod(prime[a] for a in p),p.count(1))
                   for p in parts(10-n) if (qp+n+sum(p)-len(p))%2==0]
            if not tails:
                continue
            for d in gaps(n,6):
                if any(tuple(d[j] for j in r)<d for r in stabilizers):
                    continue
                a=sum(x==0 and q[i]==i for i,x in enumerate(d))
                b=sum(x==0 and q[i]==C[i] for i,x in enumerate(d))
                # All exterior points on marked paths are moved by g
                # and by the relative permutation. Pure exterior fixed
                # points are the only further agreements with either pin.
                for code,fix in tails:
                    h=16-max(a,b)-fix
                    flags.append(1 if h==0 else -1 if h<5 else 0)
                    ss.append(pid[q]);gg.append(d);tt.append(code)
    return (np.array(ss,dtype=np.int32),np.array(gg,dtype=np.uint8),
            np.array(tt,dtype=np.int32),np.array(flags,dtype=np.int8))

src=r'''
#include <cstdint>
extern "C" void fill(int n,const int*ss,const uint8_t*g,const int*tt,int nh,
 const uint8_t*mid,const uint8_t*mt,const int*offset,const int*dim,
 const int*tab,int*mat,int width){
 const int pr[]={0,2,3,5,7,11,13,17,19,23,29,31,37,41,43,47,53};
 for(int i=0;i<n;i++,g+=6,mat+=width){
   int len[64]={}, pc[64];for(int m=1;m<64;m++){
     len[m]=len[m&(m-1)]+1+g[__builtin_ctz(m)];pc[m]=pr[len[m]];
   }
   const uint8_t*id=mid+nh*ss[i];int cache[203]={};
   for(int j=0;j<nh;j++){
     int m=id[j],z=cache[m];
     if(!z){
       z=tt[i];const uint8_t*part=mt+7*m;
       while(*part)z*=pc[*part++];
       cache[m]=z;
     }
     int*out=mat+offset[j];const int*x=tab+7*z;
     for(int t=0;t<dim[j];t++)out[t]+=x[t];
   }
 }
}
'''
def independent_rows(A,p=1009):
    piv={}
    ids=[]
    for j,row in enumerate(A):
        v=np.asarray(row,dtype=np.int64)%p
        for i in sorted(piv):
            if v[i]:
                v=(v-v[i]*piv[i])%p
        nz=np.flatnonzero(v)
        if len(nz):
            i=int(nz[0])
            piv[i]=v*pow(int(v[i]),-1,p)%p
            ids.append(j)
    return ids

def run(lib,d):
    lib.fill.argtypes=[ctypes.c_int,ctypes.c_void_p,ctypes.c_void_p,
                       ctypes.c_void_p,ctypes.c_int]+[ctypes.c_void_p]*6+[ctypes.c_int]
    lib.fill.restype=None
    s,g,t,flag=rows()
    n=len(flag)
    assert (n,np.count_nonzero(flag),np.count_nonzero(flag==1))==(778870,88,2)
    loc=np.flatnonzero(flag)
    ordinary=np.flatnonzero(flag==0)
    target=np.where(flag[loc]==1,119,-1).astype(np.int64)
    print("full branch generated:",n,"even orbits;",len(loc),"constrained",flush=True)
    orbs=[orbit(q) for q in P6 if orbit(q)[0]==q]
    for name,predicate in [
        ("preserve 4+2",lambda u:all(u[i]<4 for i in range(4))),
        ("all marked",lambda u:True)]:
        hs=[];offs=[];dims=[];width=0
        for o in orbs:
            if predicate(o[0]):
                dim=len(char[parity(o[0])])
                for u in o:
                    hs.append(inv(u));offs.append(width);dims.append(dim)
                width+=dim
        offs=np.array(offs,dtype=np.int32)
        dims=np.array(dims,dtype=np.int32)
        lookup=np.array([[mid[masks(tuple(h[a] for a in q))] for h in hs]
                         for q in P6],dtype=np.uint8)
        def feature(indices):
            a=np.ascontiguousarray(s[indices]);b=np.ascontiguousarray(g[indices])
            c=np.ascontiguousarray(t[indices])
            out=np.zeros((len(a),width),dtype=np.int32)
            lib.fill(len(a),a.ctypes.data,b.ctypes.data,c.ctypes.data,len(hs),
                     lookup.ctypes.data,masktab.ctypes.data,offs.ctypes.data,
                     dims.ctypes.data,tab.ctypes.data,out.ctypes.data,width)
            return out
        L=feature(loc)
        rr=independent_rows(L)
        rank_aug=len(independent_rows(np.column_stack((L,target))))
        print(name,"features",width,"local ranks modulo 1009",len(rr),rank_aug,flush=True)
        if rank_aug>len(rr):
            # Do not infer Q-inconsistency from one modular rank.
            print("Skipping this family; no unrestricted conclusion.",flush=True)
            continue
        E=L[rr]
        target0=target[rr]
        rng=np.random.default_rng(42)
        use=rng.choice(ordinary,1000,replace=False)
        # One on-disk array, never a dense floating copy of the full quotient.
        path=d/"matrix.bin"
        M=np.memmap(path,dtype=np.int32,mode="w+",shape=(n,width))
        for lo in range(0,n,8192):
            M[lo:lo+8192]=feature(slice(lo,min(n,lo+8192)))
        assert np.array_equal(M[loc],L)
        print("all orbit features evaluated",flush=True)
        scale=np.maximum(1,np.max(np.abs(L),axis=0)).astype(float)
        e=E/scale
        e=np.hstack((e,-e))
        for margin in (0.01,0.00001,0.):
            for it in range(45):
                a=M[use]/scale
                aa=np.hstack((a,-a))
                res=linprog(np.ones(2*width),A_ub=np.vstack((-aa,aa)),
                            b_ub=np.repeat([1-margin,119-margin],len(use)),
                            A_eq=e,b_eq=target0,bounds=(0,None),method="highs-ds")
                if not res.success:
                    print("margin",margin,"search status",res.status,flush=True)
                    break
                v=(res.x[:width]-res.x[width:])/scale
                nz=np.flatnonzero(abs(v)>1e-14)
                value=np.empty(n)
                for lo in range(0,n,8192):
                    value[lo:lo+8192]=np.einsum("ij,j->i",M[lo:lo+8192],v)
                vo=value[ordinary]
                viol=np.maximum(-1+margin-vo,vo-119+margin)
                if max(viol)>2e-7:
                    bad=np.flatnonzero(viol>1e-7)
                    take=bad[np.argsort(viol[bad])[-min(80,len(bad)):]]
                    use=np.unique(np.r_[use,ordinary[take],
                                       ordinary[rng.choice(bad,min(30,len(bad)),replace=False)]])
                    continue
                # Solve an independent square minor exactly for the pivot
                # coefficients; rational roundoff only in the free coefficients.
                q=L[:,nz]
                ii=independent_rows(q)
                jj=independent_rows(q[ii].T)
                assert len(ii)==len(jj)
                free=[j for j in range(len(nz)) if j not in jj]
                w=[sp.Rational(round(v[j]*10**14),10**14) for j in nz]
                rhs=sp.Matrix([int(target[j]) for j in ii])
                for j in free:
                    rhs-=sp.Matrix(q[ii,j].tolist())*w[j]
                B=sp.Matrix(q[np.ix_(ii,jj)].tolist())
                sol=B.inv(method="DM")*rhs
                for j,x in zip(jj,sol):
                    w[j]=x
                den=lcm(*(int(x.q) for x in w))
                z=np.array([int(x*den) for x in w],dtype=object)
                assert np.array_equal(q.astype(object)@z,target.astype(object)*den)
                low,high=120*den,-den
                for lo in range(0,len(ordinary),4096):
                    ids=ordinary[lo:lo+4096]
                    y=M[ids[:,None],nz].astype(object)@z
                    low=min(low,min(y));high=max(high,max(y))
                print("exact ordinary density extrema",
                      sp.Rational(den+low,120*den),sp.Rational(den+high,120*den),
                      flush=True)
                if low>=-den and high<=119*den:
                    print("FULL bounded rational pinned witness:",name,
                          "denominator",den,"indices/numerators",
                          list(zip(nz.tolist(),z.tolist())),flush=True)
                    return
                break
        del M
        path.unlink()

with tempfile.TemporaryDirectory(dir=".") as name:
    d=Path(name).resolve()
    (d/"f.cpp").write_text(src)
    subprocess.run([shutil.which("g++") or "clang++","-O3","-shared","-fPIC",
                    str(d/"f.cpp"),"-o",str(d/"f.so")],check=True)
    run(ctypes.CDLL(str(d/"f.so")),d)
```
