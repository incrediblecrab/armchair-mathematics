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
        for j,h in enumerate(f):
            w[i+j]+=c*h
    return tuple(w)

# gamma vector of 1+x+...+x^s, in degree s.
@cache
def geom(s):
    return tuple((-1)**i*comb(s-i,i) for i in range(s//2+1))

@cache
def interval(q,a,aug):
    if not a: return (1,)
    p=[0]*((a-1+aug)//2+1)
    for j in range(a):
        u=(-1)**(a-j+1)*Q(q,a,j)
        for i,c in enumerate(mul(interval(q,j,1),geom(a-j-1+aug))):
            p[i]+=u*c
    return tuple(p)

@cache
def source(j,gap,internal):
    return tuple((-1)**(gap+1)*c for c in
                 mul(interval(1,j,1),geom(gap-1+internal)))

def rows(d,q,k):
    r=d+k
    W=[[[0]*((r+1)//2) for _ in range(r)] for _ in range(d+1)]
    for a in range(1,d+1):
        for j in range(a+k):
            v=mul(source(j,a+k-j,a<d),interval(q,d-a,0))
            for i,z in enumerate(v): W[a][j][i]+=z
            for b in range(1,j-k+1):
                h=j-k-b
                u=Q(q,d-b,a-b)*(-1)**h*q**(h*(h+1)//2)*Q(q,a-b-1,h)
                for i,z in enumerate(v): W[b][j][i]-=u*z
    for a in range(1,d+1):
        L=(q**a-1)//(q-1)
        if a==d: types=[(d+1,1)]
        else:
            types=[(h,comb(d+1,h)*sum((-1)**i*comb(d+1-h,i)*Q(q,d-h-i,a-h-i)
                                       for i in range(a-h+1))) for h in range(a+1)]
        assert sum(c for _,c in types)==Q(q,d,a)
        yield a,L,types,np.array(W[a],dtype=object)

def diff(A,axis,start):
    p=np.moveaxis(A,axis,0)[start:]
    for j in range(1,len(p)):
        p[j:]=p[j:]-p[j-1:-1]
    assert not np.any(p[-1])

def controls(d,r):
    k=r-d
    q0=max(2,k+1)
    dw=r-1
    dq=dw*(d-1)
    weights=np.arange(1,k+dw+3,dtype=object)
    m,n=weights[:,None],weights[None,:]
    qs=range(2,q0+dq+2)
    D=(r-1)//2
    dx=np.maximum(0,np.arange(len(weights)-1)-k)
    keep=dx[:,None]+dx[None,:]<=dw
    A=np.empty((len(qs),int(keep.sum()),D+1),dtype=object)
    origins=[]
    for iq,q in enumerate(qs):
        Y=np.zeros((len(weights),len(weights),D+1),dtype=object)
        for a,L,types,W in rows(d,q,k):
            # All moments past the last nonzero row of W can be omitted.
            ix=np.flatnonzero(np.any(W,axis=1).astype(bool))
            if not len(ix): continue
            end=int(ix[-1])+1
            B=np.zeros((len(weights),len(weights),end),dtype=object)
            for h,c in types:
                if not c: continue
                e=h*m+(L-h)*n
                b=(e>=a+k).astype(object)*c
                B[:,:,0]+=b
                for j in range(1,end):
                    b=b*(e-j+1)//j
                    B[:,:,j]+=b
            Y+=B[:,:,ix]@W[ix]
        E=(d+1)*m+((q**d-1)//(q-1)-d-1)*n
        Y[E<r]=0
        if q<=q0:
            O=Y[:k+1,:k+1].reshape(-1,D+1)
            origins.extend(O[np.any(O,axis=1).astype(bool)].tolist())
        diff(Y,0,k)
        diff(Y,1,k)
        U=Y[:-1,:-1]
        assert not np.any(U[~keep])
        A[iq]=U[keep]
    diff(A,0,q0-2)
    P=A[:-1].reshape(-1,D+1)
    return P[np.any(P,axis=1).astype(bool)],np.array(origins,dtype=object)

def separator(P,O,old):
    D=P.shape[1]-1
    assert (P[:,0]>=0).all() and (P[:,-1]>=0).all()
    assert (O[:,0]>0).all() and (O[:,-1]>0).all()
    def works(t,j):
        a,b=t.as_integer_ratio()
        v=np.array([(-1)**(D-j)*a**i*b**(D-i) for i in range(D+1)],dtype=object)
        return (O@v>0).all() and (P@v>=0).all()
    if old and all(works(t,j) for j,t in enumerate(old,1)): return old
    def roots(g):
        if min(g)<=0: return None
        u=np.roots([c/max(g) for c in g[::-1]])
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
                     key=lambda t:abs(log(-float(t))-center))
        t=next((v for v in trial if works(v,j)),None)
        if t is None: return None
        cuts.append(t)
    return tuple(cuts)

start=monotonic()
for r in (15,16):
    cuts=None
    for d in range(2,r):
        P,O=controls(d,r)
        cuts=separator(P,O,cuts)
        print("r,d,k",r,d,r-d,"nonzero Newton vectors",len(P),"valid origins",len(O),
              "exact cuts",None if cuts is None else tuple(map(str,cuts)),
              "seconds",round(monotonic()-start,1),flush=True)
        if cuts is None or monotonic()-start>210: break
    if cuts is None or monotonic()-start>210: break
```
