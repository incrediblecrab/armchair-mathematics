```python
from itertools import product, combinations
from functools import lru_cache
from fractions import Fraction
from math import gcd, comb
import numpy as np

def rot(w):
    a,b=w
    return ((a,b),(-b,a-b),(b-a,-a))
def rad(w): return max(abs(w[0]),abs(w[1]),abs(w[0]-w[1]))
def hull(V):
    V=sorted(set(V))
    def half(V):
        A=[]
        for x,y in V:
            while len(A)>=2:
                p,q=A[-2]; u,v=A[-1]
                if (u-p)*(y-q)>(v-q)*(x-p): break
                A.pop()
            A.append((x,y))
        return A
    return half(V)[:-1]+half(V[::-1])[:-1]
def sides(K):
    for (x,y),(u,v) in zip(K,K[1:]+K[:1]):
        g=gcd(x-u,y-v)
        yield ((v-y)//g,(x-u)//g)
def pick(K):
    es=list(zip(K,K[1:]+K[:1]))
    A=sum(x*v-y*u for (x,y),(u,v) in es)
    B=sum(gcd(x-u,y-v) for (x,y),(u,v) in es)
    return lambda m:(A*m*m+B*m)//2+1
def cv(d,f,i):
    return sum((-1)**k*comb(d+1,k)*f(i-k) for k in range(i+1))
def times(f,p,i):
    return sum(a*f(i-k) for k,a in enumerate(p[:i+1]))
def prism(L,H,p,i):
    return times(lambda k:cv(3,lambda m:(1+H*m)*L(m),k),p,i)
def pure(n,H,i):
    def L(m):
        k=2*n*m
        return (1+m*H)*sum(a*comb(k+4-j,4) for j,a in enumerate((1,2,3,2,1)))
    return cv(5,L,i)
def boundary(n,w):
    T=rot(w)
    X=pick(hull(rot((2*n,0))+rot((n+1,n))+T))
    D=pick(hull(rot((n,0))+rot(((n+2)//2,(n+1)//2))+T))
    X0=pick(hull(rot((2*n,0))))
    def penalties(H,i):
        xa=prism(X,H,[1,1,1],i); sa=prism(D,H,[1,2,1],i)
        xl=prism(X0,H,[1,1,1],i)
        f=lambda k:(1,H-1)[k] if k<2 else 0
        b=times(f,[1,2,3,2,1],i); u=times(f,[1,0,1,0,1],i)
        return (2*xa-b+3*(sa-u),2*xa-b+3*u,3*sa+6*u-4*xl-4*b,2*b-xl)
    return penalties

@lru_cache(None)
def axial_cone(w):
    W=hull(rot(w))
    F=list(sides(W))
    dset={max(a*x+b*y for x,y in W) for a,b in F}
    assert len(dset)==1
    d=dset.pop()
    x=np.arange(5*min(x for x,y in W),5*max(x for x,y in W)+1)[:,None]
    y=np.arange(5*min(y for x,y in W),5*max(y for x,y in W)+1)[None,:]
    j=np.maximum.reduce([a*x+b*y for a,b in F])
    L=np.bincount(j[j<5*d],minlength=5*d).cumsum().reshape(5,d)**2
    return {i:(int(cv(4,lambda m:L[m,0],i)),int(cv(4,lambda m:L[m],i-1).min()))
            for i in (2,3,4)}

# A simpler lower hull for the exceptional cases: use (nT)^2 at
# the endpoints instead of the four-dimensional free sum. Then every
# cross-section is a Cartesian square and needs only a planar count.
def squared_slabs(n,w):
    A=hull(rot((n,0))); B=hull(rot(w))
    normals=set(sides(A))|set(sides(B))
    support=lambda K,v:max(v[0]*x+v[1]*y for x,y in K)
    F=[(a,b,support(A,(a,b)),support(B,(a,b))-support(A,(a,b))) for a,b in normals]
    assert all(t>=0 for _,_,_,t in F)
    breaks=sorted({Fraction(0)}|{Fraction(k,t) for *_,t in F for k in range(1,t)})
    L=pick(B)
    center={i:cv(5,lambda m:L(m)**2,i) for i in (2,3,4)}
    step={i:None for i in center}
    for s in breaks:
        p,d=s.as_integer_ratio()
        K=[0]
        for m in range(1,5):
            x=np.arange(m*min(x for x,y in B),m*max(x for x,y in B)+1)[:,None]
            y=np.arange(m*min(y for x,y in B),m*max(y for x,y in B)+1)[None,:]
            counts=0
            for k in range(m):
                ok=np.ones((x.size,y.size),dtype=bool)
                for a,b,h,t in F: ok &= d*(a*x+b*y-m*h-k*t)<=p*t
                counts+=int(ok.sum())**2
            K.append(counts)
        for i in step:
            v=cv(5,K.__getitem__,i)
            step[i]=v if step[i] is None else min(step[i],v)
    return {i:(center[i],step[i]) for i in center}

# Exact minimum of a maximum of affine functions on integer H>=h.
def minmax(lines,h):
    if max(b for a,b in lines)<0: return float("-inf")
    critical={h}
    for (a,b),(c,d) in combinations(lines,2):
        if b!=d:
            k=(c-a)//(b-d)
            critical.update(max(h,k+j) for j in (0,1))
    return min(max(a+k*b for a,b in lines) for k in critical)

W=sorted({min(rot(w)) for w in product(range(-24,25),repeat=2) if rad(w)<=24})
glob={i:None for i in (2,3,4)}
h1={2:None,3:None}
failed=[]
cnt=rescued=0
for n in range(1,13):
    for w in W:
        if n>=2 and rad(w)<=2*n: continue
        cnt+=1
        pen=boundary(n,w)
        cone=axial_cone(w) if rad(w) else {}
        lines={}
        for i in glob:
            pure0=pure(n,0,i)
            L=[(pure0,pure(n,1,i)-pure0)]
            if cone:
                base,step=cone[i]
                L.append((base-step,step))
            lines[i]=L
        def gaps(i,one):
            z,p=pen(0,i),pen(1,i)
            if one: return min(max(a+b for a,b in lines[i])-v for v in p)
            return min(minmax([(a-u,b-(v-u)) for a,b in lines[i]],2) for u,v in zip(z,p))
        if min(gaps(i,False) for i in glob)<0:
            slab=squared_slabs(n,w)
            for i,ab in slab.items(): lines[i].append(ab)
            if min(gaps(i,False) for i in glob)>=0: rescued+=1
        for i in glob:
            v=gaps(i,False)
            if v<0: failed.append((n,w,i,v))
            if glob[i] is None or v<glob[i][0]: glob[i]=(v,n,w)
            if i<4:
                v=gaps(i,True)
                if h1[i] is None or v<h1[i][0]: h1[i]=(v,n,w)
print("finite residual pairs:",cnt,"resolved by planar-square slab refinement:",rescued)
print("H>=2 degreewise minimum certified gap and one attaining (n,w):",glob)
print("H=1 degreewise minimum certified gap and one attaining (n,w):",h1)
print("remaining negative lower bounds:",failed)
```
