```python
from functools import lru_cache
from itertools import product
from fractions import Fraction
from math import prod, factorial
from time import monotonic
import numpy as np
import sympy as sp
from sympy.polys.matrices import DomainMatrix

P = 65537
q = sp.symbols("q")
survivors = {(7,1,1,0), (6,2,1,0), (10,1,1,0)}

def shapes(n):
    return [(a,b,c,n-a-b-c) for a in range(n,0,-1)
            for b in range(min(n-a,a),0,-1)
            for c in range(min(n-a-b,b),0,-1) if 0 <= n-a-b-c <= c]

def sources(L):
    def rec(t):
        a=t[0]; k=len(a)
        if k==1:
            if a[0]%3==0: yield t
        else:
            for b in product(*(range(y,x+1) for x,y in zip(a,a[1:]))):
                if (sum(a)-sum(b))%3==(0,0,1,2)[k-1]:
                    yield from rec((b,)+t)
    return sorted(rec((L,)))

def raw(L, exact):
    top=L+(0,)
    def inter(a,b):
        return all(x>=z>=y for x,y,z in zip(a,a[1:],b))
    @lru_cache(None)
    def coeff(a,b,i):
        z=a[i]-i
        n=prod(z-y+h for h,y in enumerate(b))
        d=prod(z-y+h for h,y in enumerate(a) if h!=i)
        return Fraction(n,d) if exact else n*pow(d,-1,P)%P
    @lru_cache(80000)
    def simple(t,k):
        a=t[k]; b=t[k-1] if k else (); up=t[k+1] if k<3 else top
        out=[]
        for i,v in enumerate(a):
            if not v: continue
            c=a[:i]+(v-1,)+a[i+1:]
            if not inter(up,c) or not inter(c,b): continue
            h=coeff(a,b,i)
            if h: out.append((t[:k]+(c,)+t[k+1:],h))
        return tuple(out)
    @lru_cache(80000)
    def root(t,j):
        if j==3: return simple(t,j)
        acc={}
        for u,x in simple(t,j):
            for a,y in root(u,j+1): acc[a]=acc.get(a,0)+x*y
        for u,x in root(t,j+1):
            for a,y in simple(u,j): acc[a]=acc.get(a,0)-x*y
        if exact: return tuple((a,x) for a,x in acc.items() if x)
        return tuple((a,x%P) for a,x in acc.items() if x%P)
    S=sources(L); cols={}
    for t in S:
        ss=(0,)+tuple(map(sum,t)); col={}
        for j in range(4):
            w=ss[j+1]-ss[j]
            vec={t:1}
            for d in range(1,w-w%3+1):
                nxt={}
                for u,x in vec.items():
                    for a,y in root(u,j): nxt[a]=nxt.get(a,0)+x*y
                vec=({a:x for a,x in nxt.items() if x} if exact else
                     {a:x%P for a,x in nxt.items() if x%P})
                if d%3==0:
                    for a,x in vec.items():
                        assert a not in col
                        col[a]=(x,(w-d)*x)
        cols[t]=col
    root.cache_clear(); simple.cache_clear(); coeff.cache_clear()
    return S,cols

def block(S,C,sg,exact):
    O=[]
    for t in S:
        x=t[0][0]; u,v=t[1]
        s=((u+v-x,),)+t[1:]
        if t<s:
            h=sg*(-1)**v*(factorial(u-x)//factorial(x-v))
            O.append(((t,1),(s,h if exact else h%P)))
        elif t==s and sg==(-1)**v:
            O.append(((t,1),))
    rows=sorted({a for orb in O for t,_ in orb for a in C[t]})
    idx={a:i for i,a in enumerate(rows)}
    A=(sp.zeros(len(rows),len(O)) if exact else
       np.zeros((len(rows),len(O)),dtype=np.int64))
    B=A.copy()
    for c,orb in enumerate(O):
        for t,h in orb:
            for a,(x,y) in C[t].items():
                i=idx[a]; A[i,c]+=h*x; B[i,c]+=h*y
    return (A,B) if exact else (A%P,B%P)

def pivots(H):
    H=H.copy(); perm=list(range(H.shape[0])); I=[]; J=[]; det=1
    for j in range(H.shape[1]):
        k=len(J); ix=np.flatnonzero(H[k:,j])
        if ix.size==0: continue
        u=k+int(ix[0])
        if u!=k:
            H[[k,u],j:]=H[[u,k],j:]; perm[k],perm[u]=perm[u],perm[k]
        v=int(H[k,j]); det=det*v%P
        I.append(perm[k]); J.append(j)
        ix=np.flatnonzero(H[k+1:,j])+k+1
        if ix.size:
            f=H[ix,j]*pow(v,-1,P)%P
            H[ix,j:]=(H[ix,j:]-f[:,None]*H[k,j:])%P
    return I,J,det

start=monotonic()
for N in (9,12,15,18):
    count=nonempty=ncols=rsum=0
    minor_product=1
    for L in shapes(N):
        S,C=raw(L,False)
        for sg in (1,-1):
            A,B=block(S,C,sg,False)
            I,J,det=pivots(A)
            n=A.shape[1]; r=len(J)
            count+=1; nonempty+=int(n>0); ncols+=n; rsum+=r
            minor_product=minor_product*det%P
            assert (r<n)==(sg==-1 and L in survivors)
            if r==n: continue
            Se,Ce=raw(L,True)
            Ae,Be=block(Se,Ce,sg,True)
            M=Ae+q*Be; Cq=M.extract(I,J)
            dm=DomainMatrix.from_Matrix(Cq)
            dc=dm.domain.to_sympy(dm.det())
            ratio=sp.factor(dc/dc.subs(q,0))
            F=[j for j in range(n) if j not in J]
            U,V=dm.unify(DomainMatrix.from_Matrix(-M.extract(I,F)))
            Xden,den=U.solve_den(V)
            X=Xden.to_Matrix(); scale=U.domain.to_sympy(den)
            check=M[:,J]*X+scale*M[:,F]
            assert all(sp.expand(x)==0 for x in check)
            assert scale.subs(q,0)!=0
            print("pencil certificate L,det(C(q))/det(C(0)),free columns,"
                  "exact residual shape:",L,ratio,F,check.shape,flush=True)
    print("simple-root recursion N,blocks,nonempty,cols,Rsum,"
          "product of pivot minors mod 65537,elapsed:",
          N,count,nonempty,ncols,rsum,minor_product,round(monotonic()-start,1),flush=True)
```
