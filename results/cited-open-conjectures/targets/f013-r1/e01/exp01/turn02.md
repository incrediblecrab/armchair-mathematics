```python
from math import gcd
from collections import Counter
import numpy as np
from time import monotonic

start = monotonic()
rng = np.random.default_rng(413729)
counts = Counter()
records = {}
hit = None

def measure(N, P, F, phase):
    global hit
    if not P:
        return
    n = len(P)
    h = np.tile(np.arange(N, dtype=np.int32), (n,1))
    for j in range(max(map(len,P))):
        ar = np.array([p[j] if j<len(p) else (0,0) for p in P], dtype=np.int32)
        h -= ar[:,1,None]*F[ar[:,0]]
    A = np.bincount((h+np.arange(n)[:,None]*N).ravel(), minlength=n*N).reshape(n,N)
    counts[phase,'tested'] += n
    poly = (2*A[:,::2].sum(axis=1)==N)
    counts[phase,'polynomial'] += int(poly.sum())
    # Eliminate v from the three local equalities/inequalities in the prompt:
    # necessary: 2d-e >= 3b+2c and 2e-d >= 2b+3c.
    d,b,c,e = (A[:,i:N-3+i] for i in range(4))
    L = np.minimum(2*d-e-3*b-2*c, 2*e-d-2*b-3*c)
    L[(b==0)|(c==0)] = -1000000
    idx = np.flatnonzero((L>=0).any(axis=1))
    counts[phase,'shape'] += len(idx)
    counts[phase,'shape_and_polynomial'] += int(poly[idx].sum())
    for name, mask in [('all', np.ones(n,dtype=bool)), ('poly', poly)]:
        if not mask.any():
            continue
        rows = np.flatnonzero(mask)
        i,j = np.unravel_index(L[rows].argmax(), (len(rows),L.shape[1]))
        i = rows[i]
        val = int(L[i,j])
        key = phase,name
        if key not in records or val>records[key][0]:
            records[key] = (val,N,P[i],int(j),A[i,j:j+4].tolist())
    for i in idx[poly[idx]]:
        a = A[i,:int(h[i].max())+1]
        B = np.cumsum(a*np.where(np.arange(len(a))%2,-1,1))*np.where(np.arange(len(a))%2,-1,1)
        assert B[-1] == 0
        T = np.convolve(B[:-1],[1,3,8,3,1])
        U = np.convolve(B[:-1],[0,3,2,3,0])
        ms = np.flatnonzero((T==0)&(U>0))
        if len(ms) and min(T.min(),U.min())>=0:
            s = N-sum(v*r for v,r in P[i])
            q = [1]*s+[v for v,r in P[i] for _ in range(r)]
            heights = [sum(k*v%N for v in q)//N for k in range(N)]
            assert list(a)==[heights.count(j) for j in range(len(a))]
            assert np.array_equal(T+U,np.convolve(a,[1,5,5,1]))
            assert np.array_equal(T-U,np.convolve(B[:-1],[1,0,6,0,1]))
            hit = (N,s,P[i],len(q)+2,ms.tolist(),a.tolist(),T.tolist(),U.tolist())
            return

def all_parts(s, lo=2, p=()):
    if len(p)>=3 and (s or gcd(*(v for v,r in p))==1):
        yield p
    for v in range(lo,s+1):
        for r in range(1,s//v+1):
            yield from all_parts(s-r*v,v+1,p+((v,r),))

def table(N):
    k = np.arange(N,dtype=np.int32)
    return (np.arange(N+1,dtype=np.int32)[:,None]*k//N).astype(np.int16)

def exhaustive():
    for N in range(6,55,2):
        F = table(N)
        P = []
        for p in all_parts(N):
            P.append(p)
            if len(P)==512:
                measure(N,P,F,'all3+')
                if hit:
                    return
                P = []
        measure(N,P,F,'all3+')
        if hit:
            return

def sample(N, trials):
    # Three distinct nonunit weights with random multiplicities, or more
    # distinct weights sampled preferentially near rational fractions of N.
    for _ in range(trials):
        rem = N
        p = Counter()
        ntypes = int(rng.integers(3,8))
        for j in range(ntypes):
            cap = rem//(ntypes-j)
            if cap<2:
                break
            mode = int(rng.integers(4))
            if mode==0:
                v = int(rng.integers(2,cap+1))
            elif mode==1:
                v = min(cap,max(2,N//int(rng.integers(3,65))+int(rng.integers(-2,3))))
            elif mode==2 and p:
                old = int(rng.choice(list(p)))
                v = min(cap,max(2,old*int(rng.integers(1,5))+int(rng.integers(-2,3))))
            else:
                v = int(rng.integers(2,min(cap,25)+1))
            capr = max(1,rem//(v*(ntypes-j)))
            r = 1 if rng.integers(3)==0 else int(rng.integers(1,capr+1))
            p[v] += r
            rem -= v*r
        if len(p)>=3 and (rem or gcd(*p)==1):
            yield tuple(sorted(p.items()))

exhaustive()
if not hit:
    for N in [96,120,128,180,210,240,256,300,360,420,480,512,600,720,840,960,1024,1260,1440,1680,1920,2048]:
        F = table(N)
        P = []
        for p in sample(N,70000):
            P.append(p)
            if len(P)==256:
                measure(N,P,F,'sample3+')
                P = []
                if hit or monotonic()-start>252:
                    break
        measure(N,P,F,'sample3+')
        if hit or monotonic()-start>252:
            break
print("Counts:",dict(counts))
print("Best local margins (margin,N,nonunit weight/multiplicity pairs,left degree,[d,b,c,e]):",records)
print("Certificate (N,ones,nonunit pairs,dimension,missing degrees,A,T,U):",hit)
```
