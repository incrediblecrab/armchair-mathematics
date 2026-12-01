```python
# A tree of parallel connections: projective geometries attached to
# different points of a common line, allowing several at each point.
from functools import lru_cache as memo
from math import comb,log
import numpy as np,sympy as sp,random,time
@memo(None)
def Q(n,k,q):
    if k==0 or k==n:return 1
    return comb(n,k) if q==1 else Q(n-1,k-1,q)+q**k*Q(n-1,k,q)
@memo(None)
def g(d):return tuple((-1)**i*comb(d-i,i) for i in range(d//2+1))
def pg(r,q):return ('p',r,q if r>1 else 1)
def ds(L):
    L=tuple(sorted(U for T in L for U in (T[2] if T[0]=='d' else [T]) if U[1]))
    return ('d',sum(U[1] for U in L),L) if len(L)>1 else L[0] if L else pg(0,1)
def star(r,n,B):
    B=tuple(sorted(tuple(sorted(t for t in b if t[1]>1)) for b in B))
    B=tuple(b for b in B if b)
    if r==1:B=(tuple(sorted(t for b in B for t in b)),) if B else ()
    if not B:return pg(r,n-1 if r==2 else 1)
    if r==1 and len(B[0])==1:return B[0][0]
    return ('s',r+sum(t[1]-1 for b in B for t in b),(r,n,B))
@memo(None)
def L(T):
    t,r,a=T
    if t=='p':return tuple((pg(r-j,a),Q(r,j,a)) for j in range(r+1))
    D={}
    def add(T,w):D[T]=D.get(T,0)+w
    def accum(A,B):
        C={}
        for K,v in A.items():
            for U,w in B:
                J=tuple(sorted((*K,U)));C[J]=C.get(J,0)+v*w
        return C
    if t=='d':
        A={():1}
        for U in a:A=accum(A,L(U))
        for K,v in A.items():add(ds(K),v)
    if t=='s':
        c,n,B=a
        for j,hits,mult in [(0,set(),1),(c,set(range(len(B))),1)]+(
            [(1,{i},1) for i in range(len(B))]+[(1,set(),n-len(B))] if c==2 else []):
            if not mult:continue
            groups=[];parts={():mult}
            for i,b in enumerate(B):
                A={():1}
                for _,d,q in b:
                    opts=[]
                    for k in range(d+1):
                        through=Q(d-1,k-1,q) if k else 0
                        w=through if i in hits else Q(d,k,q)-through
                        if w:opts.append((pg(d-k,q),w))
                    A=accum(A,opts)
                if i in hits:parts=accum(parts,[(ds(K),v) for K,v in A.items()])
                else:groups.append(A)
            C={():1}
            for A in groups:C=accum(C,A.items())
            for K,w in C.items():
                V=star(c-j,n if not j else 1,K)
                for P,v in parts.items():add(ds((*P,V)),v*w)
    return tuple(D.items())
@memo(None)
def H(T):
    r=T[1]
    if not r:return (1,)
    A=[(-1)**(r+1)*v for v in g(r-1)]
    for V,v in L(T):
        j=r-V[1]
        if not 0<j<r:continue
        for k,b in enumerate(g(j)):
            for l,e in enumerate(H(V)):A[k+l]+=(-1)**(j+1)*v*b*e
    return tuple(A)
rng=random.Random(222);best=(100,None);start=time.time();N=0
for it in range(1200):
    b=rng.randint(2,5);n=rng.choice([b,b+1,100,100003])
    B=[[pg(rng.randint(2,4),rng.choice([2,4,31,1009]))] for _ in range(b)]
    T=star(2,n,B)
    if T[1]<5 or T[1]>15:continue
    a=H(T);d=len(a)-1;s=(a[0]/a[-1])**(1/d);N+=1
    R=np.roots([b/a[0]*s**i for i,b in enumerate(a)][::-1])
    if max(abs(x.imag) for x in R)>1e-8:
        f=sp.Poly.from_list(list(a[::-1]),sp.Symbol('t'))
        if sum(m for _,m in f.intervals())<d:
            print('FOUND',T,a,f.intervals());break
    R=sorted(abs(R));sep=min(log(y/x) for x,y in zip(R,R[1:]))
    if sep<best[0]:best=sep,T
    if it%10==0:H.cache_clear();L.cache_clear()
    if time.time()-start>65:break
print('sampled',N,'closest',best,'sec',round(time.time()-start,1))
```
