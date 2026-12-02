```python
from math import comb, log
from fractions import Fraction
from functools import cache
from time import monotonic
import numpy as np

@cache
def Q(q,a,b):
    if b<0 or b>a: return 0
    if b==0 or b==a: return 1
    return Q(q,a-1,b-1)+q**b*Q(q,a-1,b)

def mul(p,f):
    w=[0]*(len(p)+len(f)-1)
    for i,c in enumerate(p):
        for j,h in enumerate(f): w[i+j]+=c*h
    return tuple(w)

@cache
def I(q,a,aug):
    if not a: return (1,)
    p=[0]*(a+aug)
    for j in range(a):
        u=(-1)**(a-j+1)*Q(q,a,j)
        for i,c in enumerate(mul(I(q,j,1),(1,)*(a-j+aug))): p[i]+=u*c
    return tuple(p)

@cache
def gamma(f):
    p=list(f)
    D=len(p)-1
    g=[]
    for i in range(D//2+1):
        g.append(p[i])
        for j in range(D-2*i+1): p[i+j]-=g[-1]*comb(D-2*i,j)
    assert not any(p)
    return tuple(g)

def rowdata(d,q,k):
    r=d+k
    W=[[[0]*((r+1)//2) for _ in range(r)] for _ in range(d+1)]
    for a in range(1,d+1):
        last=gamma(I(q,d-a,0))
        for j in range(a+k):
            p=a+k-j
            left=gamma(mul(I(1,j,1),(1,)*(p+(a<d))))
            v=tuple((-1)**(p+1)*c for c in mul(left,last))
            for i,c in enumerate(v): W[a][j][i]+=c
            for b in range(1,j-k+1):
                h=j-k-b
                u=Q(q,d-b,a-b)*(-1)**h*q**(h*(h+1)//2)*Q(q,a-b-1,h)
                for i,c in enumerate(v): W[b][j][i]-=u*c
    for a in range(1,d+1):
        L=(q**a-1)//(q-1)
        if a==d: types=[(d+1,1)]
        else:
            types=[(h,comb(d+1,h)*sum((-1)**i*comb(d+1-h,i)*Q(q,d-h-i,a-h-i)
                                    for i in range(a-h+1))) for h in range(a+1)]
            assert sum(c for h,c in types)==Q(q,d,a)
        yield a,L,types,np.array(W[a],dtype=object)

def diff(A,axis,start):
    p=np.moveaxis(A,axis,0)[start:]
    for j in range(1,len(p)): p[j:]=p[j:]-p[j-1:-1]
    assert not np.any(p[-1])

def controls(d,r):
    k=r-d
    q0=max(2,k+1)
    dw=r-1
    dq=dw*(d-1)
    weights=np.arange(1,k+dw+3,dtype=object)
    m,n=weights[:,None],weights[None,:]
    qs=range(2,q0+dq+2)
    S=np.empty((len(qs),len(weights),len(weights),(r+1)//2),dtype=object)
    for iq,q in enumerate(qs):
        Y=S[iq]
        Y.fill(0)
        for a,L,types,W in rowdata(d,q,k):
            # For fixed dimension W is independent of the number of marks;
            # aggregate the subset counts before multiplying by W.
            B=np.zeros((len(weights),len(weights),r),dtype=object)
            for h,c in types:
                if not c: continue
                e=h*m+(L-h)*n
                b=(e>=a+k).astype(object)*c
                B[:,:,0]+=b
                for j in range(1,r):
                    b=b*(e-j+1)//j
                    B[:,:,j]+=b
            Y+=B@W
        size=(d+1)*m+((q**d-1)//(q-1)-d-1)*n
        Y[size<r]=0
    D=(r-1)//2
    O=S[:q0-1,:k+1,:k+1].reshape(-1,D+1).copy()
    O=O[np.any(O,axis=1).astype(bool)]
    diff(S,1,k)
    diff(S,2,k)
    S=S[:,:-1,:-1]
    dx=np.maximum(0,np.arange(S.shape[1])-k)
    keep=dx[:,None]+dx[None,:]<=dw
    assert not np.any(S[:,~keep])
    A=S[:,keep,:]
    del S
    diff(A,0,q0-2)
    P=A[:-1].reshape(-1,D+1)
    P=P[np.any(P,axis=1).astype(bool)]
    return P,O

def pick(P,O,old):
    D=P.shape[1]-1
    assert (P[:,0]>=0).all() and (P[:,-1]>=0).all()
    assert (O[:,0]>0).all() and (O[:,-1]>0).all()
    def works(t,j):
        a,b=t.as_integer_ratio()
        v=np.array([(-1)**(D-j)*a**i*b**(D-i) for i in range(D+1)],dtype=object)
        return (O@v>0).all() and (P@v>=0).all()
    if old and all(works(t,j) for j,t in enumerate(old,1)): return old
    # Floating point only orders trial rationals. Certification is entirely
    # by the integer dot products above, including the chamber origins.
    def roots(g):
        z=max(g)
        if min(g)<=0: return None
        u=np.roots([c/z for c in g[::-1]])
        if np.any(u.imag!=0) or np.any(u.real>=0): return None
        return np.sort(u.real)
    ref=roots(O[0])
    assert ref is not None
    samples=[ref]
    for T in (O,P):
        for g in T[::max(1,len(T)//128)]:
            v=roots(g)
            if v is not None: samples.append(v)
    grid={-Fraction(s,16)*Fraction(2)**e for e in range(-32,8) for s in range(16,32)}
    cuts=[]
    for j in range(1,D):
        lo=max(u[j-1] for u in samples)
        hi=min(u[j] for u in samples)
        center=(log(-lo)+log(-hi))/2
        trial=sorted((t for t in grid if ref[j-1]<float(t)<ref[j]),
                     key=lambda t:(abs(log(-float(t))-center),t.denominator))
        t=next((v for v in trial if works(v,j)),None)
        if t is None: return None
        cuts.append(t)
    return tuple(cuts)

start=monotonic()
for r in (13,14):
    cuts=None
    for d in range(2,r):
        P,O=controls(d,r)
        cuts=pick(P,O,cuts)
        print("r,d,k",r,d,r-d,"nonzero slots",len(P),"valid origins",len(O),
              "exact cuts",None if cuts is None else tuple(map(str,cuts)),
              "seconds",round(monotonic()-start,1),flush=True)
        if cuts is None or monotonic()-start>235: break
    if cuts is None or monotonic()-start>235: break
```
