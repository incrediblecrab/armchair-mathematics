```python
from itertools import product, combinations
from functools import lru_cache
from math import gcd
from time import monotonic
from ctypes.util import find_library
from shutil import which
import sympy as sp

print("native backends:", {s:find_library(s) for s in ("flint","gmp","pari")},
      {s:which(s) for s in ("Singular","gp","sage")},flush=True)

def sub(a,b): return tuple(x-y for x,y in zip(a,b))
def raised(B,j,d): return B[:j]+(tuple(x+y for x,y in zip(B[j],d)),)+B[j+1:]
def par(B): return (-1)**sum(x>y for i,x in enumerate(B) for y in B[i+1:])
def put(v,i,a):
    t=v.get(i,0)+a
    if t: v[i]=t
    elif i in v: del v[i]
def apply(M,v):
    y={}
    for i,a in v.items():
        for j,b in M[i].items(): put(y,j,a*b)
    return y

def block(w,m,res,eps):
    n=len(res); alt=(n==5)
    def fold(B):
        if alt:
            if len(set(B))<n: return (),0
            return tuple(sorted(B)),par(B)
        if B[0]>B[1]: return (B[1],B[0])+B[2:],eps
        return B,0 if eps<0 and B[0]==B[1] else 1
    def mark(B,j):
        if alt:
            rest=B[:j]+B[j+1:]
            return (B[j],tuple(sorted(rest))),0 if len(set(rest))<n-1 else (-1)**j*par(rest)
        if j==0: return (0,B),1
        if j==1: return (0,(B[1],B[0])+B[2:]),eps
        A,s=fold(B)
        return (j,A),s
    @lru_cache(None)
    def labels(v):
        def rec(B,t):
            j=len(B)
            if j==n-1:
                if sum(t)%m==res[j]:
                    A=B+(t,); X,s=fold(A)
                    if s and A==X: yield A
                return
            for z in product(*(range(k+1) for k in t)):
                if sum(z)%m!=res[j]: continue
                if alt and B and B[-1]>=z: continue
                if not alt and j==1 and (B[0]>z or B[0]==z and eps<0): continue
                yield from rec(B+(z,),sub(t,z))
        return tuple(sorted(rec((),v)))
    orders=sorted((d for d in product(*(range(k+1) for k in w)) if sum(d)>0 and sum(d)%m==0),
                  key=lambda d:(sum(d),d))
    tar=labels(w); ti={B:i for i,B in enumerate(tar)}
    dom=[(d,B) for d in orders for B in labels(sub(w,d))]; di={x:i for i,x in enumerate(dom)}
    mi={}; C=[]; L=[]; F=[]; FK=[]
    for d,B in dom:
        c={}; l={}; f={}
        for j in range(n):
            A=raised(B,j,d); X,s=fold(A); Y,t=mark(A,j)
            if s: put(c,ti[X],s); put(l,ti[X],s*sum(B[j]))
            if t: put(f,mi.setdefault(Y,len(mi)),t)
        C.append(c); L.append(l); F.append(f)
    for d,e in combinations(orders,2):
        v=sub(sub(w,d),e)
        if min(v)<0: continue
        for B in labels(v):
            k={}
            for a,b,sg in ((d,e,1),(e,d,-1)):
                for j in range(n):
                    X,s=fold(raised(B,j,b))
                    if s: put(k,di[a,X],sg*s)
            if k:
                assert not apply(C,k)
                FK.append(apply(F,k))
    return tar,dom,len(mi),C,L,F,FK

def mat(cols,h):
    return sp.SparseMatrix(h,len(cols),{(i,j):a for j,c in enumerate(cols) for i,a in c.items()})

# Exact sparse elimination over Q. Divide every changed row by its content.
def pivots(cols,h):
    rr={i:{} for i in range(h)}
    cc={j:set(c) for j,c in enumerate(cols) if c}
    for j,c in enumerate(cols):
        for i,a in c.items(): rr[i][j]=a
    rr={i:r for i,r in rr.items() if r}; piv=[]
    while rr:
        i=min(rr,key=lambda i:len(rr[i]))
        j=min(rr[i],key=lambda j:(len(cc[j]),abs(rr[i][j]),j))
        k=min(cc,key=lambda j:len(cc[j]))
        u=min(cc[k],key=lambda i:(len(rr[i]),abs(rr[i][k]),i))
        if (len(cc[k])-1)*(len(rr[u])-1)<(len(cc[j])-1)*(len(rr[i])-1): i,j=u,k
        r=rr.pop(i); a=r[j]
        for k in r: cc[k].remove(i)
        for u in list(cc[j]):
            row=rr[u]; b=row[j]; g=gcd(a,b); l=a//g; t=b//g
            if l!=1:
                for k in row: row[k]*=l
            for k,x in r.items():
                was=k in row
                put(row,k,-t*x)
                if was and k not in row: cc[k].remove(u)
                if not was and k in row: cc[k].add(u)
            if row:
                g=gcd(*row.values())
                if g>1:
                    for k in row: row[k]//=g
            else:
                del rr[u]
        for k in r:
            if not cc[k]: del cc[k]
        piv.append((i,j))
    return piv

for w,m,res,eps in [((2,2,2),1,(0,)*5,-1),((3,2,2),1,(0,)*5,-1),
                     ((8,7),3,(0,0,1,2),1),((8,7),3,(0,0,1,2),-1)]:
    tar,dom,h,C,L,F,FK=block(w,m,res,eps)
    print("block",w,eps,"target,domain,marked,K",len(tar),len(dom),h,len(FK),flush=True)
    ranks=[]
    for name,M,H in [("Phi",F,h),("C",C,len(tar)),("PhiK",FK,h)]:
        start=monotonic(); pv=pivots(M,H); ranks.append(len(pv))
        print(name,len(pv),"elapsed",round(monotonic()-start,2),flush=True)
    print("unexplained",ranks[0]-ranks[1]-ranks[2],"harmonics",len(tar)-ranks[1],flush=True)
    if m==1:
        c=mat(C,len(tar)); f=mat(F,h); fk=mat(FK,h); ns=c.nullspace()
        Z=sp.Matrix.hstack(fk,*[f*x for x in ns]); js=Z.rref()[1]
        for j in js:
            if j>=fk.cols:
                print("quotient rep",[(dom[i],a) for i,a in enumerate(ns[j-fk.cols]) if a])
        A,D=c.T,mat(L,len(tar)).T
        J=list(A.rref()[1]); R=list(A[:,J].T.rref()[1])
        P=A[R,J].inv()*D[R,:]; T=sp.zeros(A.cols)
        for i,j in enumerate(J): T[j,:]=P[i,:]
        V=sp.Matrix.hstack(*A.nullspace()); dims=[V.cols]
        while True:
            assert (D-A*T)*V==sp.zeros(A.rows,V.cols)
            Z=V.row_join(T*V); p=list(Z.rref()[1])
            if len(p)==V.cols: break
            V=Z[:,p]; dims.append(V.cols)
        print("pivot minor, Krylov dimensions",A[R,J].det(),dims,flush=True)
```
