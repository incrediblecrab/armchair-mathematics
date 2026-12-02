```python
from functools import cache
from fractions import Fraction
from math import comb
from time import monotonic
import numpy as np

r = 16
D = (r-1)//2
cuts = tuple(map(Fraction, ("-23/16","-25/64","-17/128","-5/128","-7/1024","-1/4096")))
tests = [[int(i == 0) for i in range(D+1)], [int(i == D) for i in range(D+1)]]
for j,t in enumerate(cuts,1):
    tests.append([(-1)**(D-j)*t.numerator**i*t.denominator**(D-i) for i in range(D+1)])
tests = np.array(tests,dtype=object).T

@cache
def Q(q,a,b):
    if b<0 or b>a: return 0
    if b==0 or b==a: return 1
    return Q(q,a-1,b-1)+q**b*Q(q,a-1,b)

def mul(v,w):
    out=[0]*(len(v)+len(w)-1)
    for i,x in enumerate(v):
        for j,y in enumerate(w): out[i+j]+=x*y
    return tuple(out)

@cache
def geom(s):
    return tuple((-1)**i*comb(s-i,i) for i in range(s//2+1))

@cache
def interval(q,a,aug):
    if a==0: return (1,)
    p=[0]*((a-1+aug)//2+1)
    for b in range(a):
        u=(-1)**(a-b+1)*Q(q,a,b)
        for i,z in enumerate(mul(interval(q,b,1),geom(a-b-1+aug))): p[i]+=u*z
    return tuple(p)

@cache
def source(j,gap,internal):
    return tuple((-1)**(gap+1)*v for v in mul(interval(1,j,1),geom(gap-1+internal)))

def rows(d,q,k):
    W=[[[0]*(D+1) for _ in range(r)] for _ in range(d+1)]
    for a in range(1,d+1):
        for j in range(a+k):
            v=mul(source(j,a+k-j,a<d),interval(q,d-a,0))
            for i,z in enumerate(v): W[a][j][i]+=z
            for b in range(1,j-k+1):
                # Sum the actual subspace Mobius numbers, rather than using
                # the partial Gaussian-binomial identity of the previous run.
                u=Q(q,d-b,a-b)*sum((-1)**h*q**comb(h,2)*Q(q,a-b,h)
                                     for h in range(j-k-b+1))
                for i,z in enumerate(v): W[b][j][i]-=u*z
    for a in range(1,d+1):
        L=(q**a-1)//(q-1)
        if a==d: types=[(d+1,1)]
        else:
            types=[(h,comb(d+1,h)*sum((-1)**i*comb(d+1-h,i)*Q(q,d-h-i,a-h-i)
                                       for i in range(a-h+1))) for h in range(a+1)]
        assert all(c>=0 for h,c in types) and sum(c for h,c in types)==Q(q,d,a)
        yield a,L,types,np.array(W[a],dtype=object)

def differences(A,axis,start):
    p=np.moveaxis(A,axis,0)[start:]
    for i in range(1,len(p)): p[i:]=p[i:]-p[i-1:-1]

def certify(d):
    k=r-d
    q0=max(2,k+1)
    dw=r-1
    dq=(d-1)*dw
    size=k+dw+2
    ix,iy=np.indices((size,size))
    order=np.maximum(0,ix-k)+np.maximum(0,iy-k)
    # Downward-closed interpolation nodes, plus the entire next-degree
    # shell to check the weight degree bound by independent evaluations.
    nodes=order<=dw+1
    keep=order<=dw
    m=(ix[nodes]+1).astype(object)
    n=(iy[nodes]+1).astype(object)
    qs=range(2,q0+dq+2)
    A=np.empty((len(qs),int(keep.sum()),D+1),dtype=object)
    norigin=0
    for iq,q in enumerate(qs):
        Y=np.zeros((len(m),D+1),dtype=object)
        for a,L,types,W in rows(d,q,k):
            idx=np.flatnonzero(np.any(W,axis=1).astype(bool))
            if not len(idx): continue
            end=int(idx[-1])+1
            B=np.zeros((len(m),end),dtype=object)
            for h,c in types:
                if not c: continue
                e=h*m+(L-h)*n
                b=(e>=a+k).astype(object)*c
                B[:,0]+=b
                for j in range(1,end):
                    b=b*(e-j+1)//j
                    B[:,j]+=b
            Y+=B[:,idx]@W[idx]
        L=(q**d-1)//(q-1)
        valid=(d+1)*m+(L-d-1)*n>=r
        Y[~valid.astype(bool)]=0
        if q<=q0:
            O=Y[(valid & (m<=k+1) & (n<=k+1)).astype(bool)]
            assert np.all(O@tests>0), (d,q,"origin")
            norigin+=len(O)
        S=np.zeros((size,size,D+1),dtype=object)
        S[nodes]=Y
        differences(S,0,k)
        differences(S,1,k)
        assert not np.any(S[order==dw+1]), (d,q,"weight degree")
        A[iq]=S[keep]
    differences(A,0,q0-2)
    assert not np.any(A[-1]), (d,"field degree")
    P=A[:-1].reshape(-1,D+1)
    P=P[np.any(P,axis=1).astype(bool)]
    V=P@tests
    assert np.all(V>=0), (d,"Newton signs",np.argwhere(V<0)[:1])
    return len(P),norigin,tuple(int(z) for z in np.sum(V==0,axis=0))

start=monotonic()
for d in range(7,16):
    p,o,z=certify(d)
    print("r,d,k",r,d,r-d,"nonzero Newton vectors",p,"valid origins",o,
          "zero sign evaluations by column (constant, leading, cuts)",z,
          "seconds",round(monotonic()-start,1),flush=True)
    if monotonic()-start>215 and d<15:
        print("resume at d =",d+1,flush=True)
        break
```
