```python
from math import comb
from functools import cache
from itertools import product
from fractions import Fraction
import numpy as np

# Rank six: try to certify whole parameter regions, not just grid points.
# On each region compute exact multivariate forward differences for
# D=B^2-4AC, AC, and -36G(-1/6)=6B-36A-C.
@cache
def gauss(q,a,b):
    if b<0 or b>a:
        return 0
    if b==0 or b==a:
        return 1
    return gauss(q,a-1,b-1)+q**b*gauss(q,a-1,b)

def mul(p,f):
    out=[0]*(len(p)+len(f)-1)
    for i,c in enumerate(p):
        for j,h in enumerate(f):
            out[i+j]+=c*h
    return out

@cache
def interval(q,a,aug):
    if not a:
        return (1,)
    p=[0]*(a+aug)
    for j in range(a):
        s=(-1)**(a-j+1)*gauss(q,a,j)
        f=mul(interval(q,j,1),[1]*(a-j+aug))
        for i,c in enumerate(f):
            p[i]+=s*c
    return tuple(p)

def gamma(p):
    p=list(p)
    n=len(p)-1
    out=[]
    for i in range(n//2+1):
        c=p[i]
        out.append(c)
        for j in range(n-2*i+1):
            p[i+j]-=c*comb(n-2*i,j)
    assert not any(p)
    return tuple(out)

@cache
def terms(d,q,k):
    r=d+k
    W=[[[0]*((r+1)//2) for j in range(r)] for a in range(d+1)]
    for a in range(1,d+1):
        for j in range(a+k):
            gap=a+k-j
            p=mul(interval(1,j,1),[1]*(gap+int(a<d)))
            if a<d:
                p=mul(p,interval(q,d-a,0))
            v=[(-1)**(gap+1)*c for c in gamma(p)]
            for i,c in enumerate(v):
                W[a][j][i]+=c
            for b in range(1,j-k+1):
                h=j-k-b
                u=gauss(q,d-b,a-b)*(-1)**h*q**(h*(h+1)//2)*gauss(q,a-b-1,h)
                for i,c in enumerate(v):
                    W[b][j][i]-=u*c
    out=[]
    for a in range(1,d+1):
        L=(q**a-1)//(q-1)
        if a==d:
            types=[(d+1,1)]
        else:
            types=[]
            for h in range(a+1):
                N=comb(d+1,h)*sum((-1)**i*comb(d+1-h,i)*gauss(q,d-h-i,a-h-i)
                                   for i in range(a-h+1))
                if N:
                    types.append((h,N))
            assert sum(N for h,N in types)==gauss(q,d,a)
        for h,N in types:
            out.append((a,h,L-h,[(j,tuple(N*c for c in w))
                                   for j,w in enumerate(W[a]) if any(w)]))
    return out

def evaluate(d,q,k,m,n):
    r=d+k
    if (d+1)*m+((q**d-1)//(q-1)-d-1)*n<r:
        return None
    g=[0]*((r+1)//2)
    for a,h,l,row in terms(d,q,k):
        e=h*m+l*n
        if e>=a+k:
            for j,w in row:
                b=comb(e,j)
                for i,c in enumerate(w):
                    g[i]+=b*c
    return tuple(g)

assert evaluate(3,2,3,1,1)==(6,270,634)
assert evaluate(3,2,3,1,2)==(125,4569,9267)
assert evaluate(3,2,3,2,1)==(252,8903,17674)

# Each axis has singleton chambers below c and a tail from c.
# For q>=k+1, every subspace of dimension >=2 has nullity >=k.
# A class of weight >=k+1 likewise saturates every subspace containing it.
# Thus every threshold e_U>=a+k is constant in each chamber.
def chambers(lo,c,degree):
    c=max(c,lo)
    return [(v,) for v in range(lo,c)]+[tuple(range(c,c+degree+2))]

def differences(tensor):
    for axis in range(3):
        v=np.moveaxis(tensor,axis,0)
        for i in range(1,len(v)):
            v[i:]=v[i:]-v[i-1:-1]
        if len(v)>1:
            assert not np.any(v[-1]), ("degree bound",axis)
    return tensor

for d in range(2,6):
    k=6-d
    # In a gamma coefficient, each term contains ONE binom(e_U,j), j<=5.
    # Its weight degree is <=5 and its q degree <=5(d-1). The remaining
    # q factors (Gaussian flag counts and subspace Mobius weights)
    # have combined degree <=binom(d,2).
    Qdeg=2*(5*(d-1)+comb(d,2))
    qparts=chambers(2,k+1,Qdeg)
    wparts=chambers(1,k+1,10)
    used=skipped=0
    # Columns: D, AC, 6B-36A-C; rows: negative, zero, positive.
    hist=[[0]*3 for _ in range(3)]
    smallest=smallcut=ratio=None
    for qs,ms,ns in product(qparts,wparts,wparts):
        origin=(qs[0],ms[0],ns[0])
        if evaluate(d,origin[0],k,origin[1],origin[2]) is None:
            assert evaluate(d,qs[-1],k,ms[-1],ns[-1]) is None
            skipped+=1
            continue
        used+=1
        v=np.empty((len(qs),len(ms),len(ns),3),dtype=object)
        for i,q in enumerate(qs):
            for j,m in enumerate(ms):
                for l,n in enumerate(ns):
                    A,B,C=evaluate(d,q,k,m,n)
                    v[i,j,l]=[B*B-4*A*C,A*C,6*B-36*A-C]
        D,AC,cut=map(int,v[0,0,0])
        z=(D,origin,evaluate(d,origin[0],k,*origin[1:]))
        smallest=z if smallest is None else min(smallest,z)
        z=(cut,origin)
        smallcut=z if smallcut is None else min(smallcut,z)
        v=differences(v)
        # Discard the extra layer used solely to validate each degree bound.
        v=v[tuple(slice(None,-1) if len(s)>1 else slice(None) for s in (qs,ms,ns))]
        for idx in np.ndindex(v.shape[:3]):
            D,AC,cut=map(int,v[idx])
            for col,t in enumerate((D,AC,cut)):
                hist[col][(t>0)-(t<0)+1]+=1
            if AC>0:
                z=(Fraction(D,AC),origin,idx)
                ratio=z if ratio is None else min(ratio,z)
    print("d,k",d,k,"valid/invalid chambers",used,skipped,
          "Newton coefficient counts (-,0,+) for D,AC,cut",hist,
          "min origin D (q,m,n), gamma",smallest,"min origin cut",smallcut,
          "min coefficient ratio D/AC where AC>0",ratio,flush=True)
```
