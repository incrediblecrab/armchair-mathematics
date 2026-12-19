```python
from collections import Counter
from functools import lru_cache
from itertools import permutations
from math import prod
from fractions import Fraction
from time import monotonic
import numpy as np

# Rank-eight screen. Exchange the two triple blocks and exchange the two
# isolated rows; clip a separating gap at the length of the row below it.
P = [(p, (-1)**sum(p[i] > p[j] for i in range(3) for j in range(i+1,3)))
     for p in permutations(range(3))]

@lru_cache(None)
def blocks(u, s):
    return tuple((x,y,z,g,h) for x in range(1,u+1) for y in range(1,u+1)
                 for z in [s-x-y] if 1 <= z <= u
                 for g in range(max(0,y-x), min(2,y)+1)
                 for h in range(max(0,z-y), min(2,z)+1))

@lru_cache(None)
def alternant(B, M, u):
    x,y,z,g,h = B
    l = (g+h,h,0)
    n = (x+g+h,y+h,z)
    w = Counter()
    for p,sgn in P:
        d = tuple(M*(n[i]-l[p[i]]) + p[i]-i for i in range(3))
        if min(d) >= 0 and max(d) <= M*u:
            w[tuple(sorted(d))] += sgn
    return {k:v for k,v in w.items() if v}

@lru_cache(None)
def predecessors(shape, d):
    gaps = tuple(x-y for x,y in zip(shape, shape[1:]+(0,)))
    tail = [sum(gaps[i:]) for i in range(len(shape)+1)]
    ans = []
    def visit(i, left, prefix):
        if i == len(shape):
            if left == 0:
                ans.append(tuple(x for x in prefix if x))
            return
        for z in range(max(0,left-tail[i+1]), min(left,gaps[i])+1):
            visit(i+1,left-z,prefix+(shape[i]-z,))
    visit(0,d,())
    return tuple(ans)

@lru_cache(maxsize=400000)
def K(shape, r):
    # r increasing, stripped of zeros. The size identity holds throughout.
    if not shape:
        return int(not r)
    if len(shape) > len(r) or r[-1] > shape[0]:
        return 0
    x = y = 0
    for i in range(len(shape)-1):
        x += shape[i]
        y += r[-1-i]
        if y > x:
            return 0
    if len(shape) == 1:
        return 1
    return sum(K(t, r[:-1]) for t in predecessors(shape, r[-1]))

@lru_cache(maxsize=512)
def design(Bs, M, u):
    rows = [alternant(B,M,u) for B in Bs]
    keys = sorted(set(k for row in rows for k in row))
    lookup = {k:i for i,k in enumerate(keys)}
    A = np.zeros((len(Bs),len(keys)), dtype=np.int64)
    for i,row in enumerate(rows):
        for k,v in row.items():
            A[i,lookup[k]] = v
    return A,keys

def count_matrix(X,Y,d,e,mu,M):
    u = mu[0]
    A,U = design(X,M,u)
    B,V = design(Y,M,u)
    shape = tuple(M*t for t in mu)
    pad = shape + (0,)*(8-len(shape))
    dim = prod(Fraction(pad[i]-pad[j]+j-i,j-i)
               for i in range(8) for j in range(i+1,8))
    dtype = np.int64 if 36*dim < 2**63 else object
    C = np.empty((len(U),len(V)),dtype=dtype)
    for i,s in enumerate(U):
        for j,t in enumerate(V):
            r = tuple(sorted(x for x in s+t+(M*d,M*e) if x))
            C[i,j] = K(shape,r)
    return A @ C @ B.T

def screen(mu):
    N,u = sum(mu),mu[0]
    stats = Counter()
    ex = {}
    for d in range(1,u+1):
        for e in range(d,u+1):
            S = N-d-e
            for i in range(3,S//2+1):
                X,Y = blocks(u,i),blocks(u,S-i)
                if not X or not Y:
                    continue
                A = count_matrix(X,Y,d,e,mu,1)
                mask = A == 3
                if i == S-i:
                    mask = np.triu(mask)
                    stats["tested"] += len(X)*(len(X)+1)//2
                else:
                    stats["tested"] += A.size
                xx,yy = np.nonzero(mask)
                if not len(xx):
                    continue
                ix,rx = np.unique(xx,return_inverse=True)
                iy,ry = np.unique(yy,return_inverse=True)
                H2 = count_matrix(tuple(X[k] for k in ix),tuple(Y[k] for k in iy),
                                  d,e,mu,2)[rx,ry]
                for h,num in zip(*np.unique(H2,return_counts=True)):
                    h = int(h)
                    stats[h] += int(num)
                    if h not in ex:
                        k = int(np.flatnonzero(H2==h)[0])
                        ex[h] = (X[xx[k]],Y[yy[k]],d,e)
                    if h not in (5,6):
                        print("DISCREPANCY mu,B1,B2,d,e,H1,H2:",mu,*ex[h],3,h,flush=True)
                        raise SystemExit
    return stats,ex

start = monotonic()
grand = Counter()
first = {}
for N in range(15,21):
    mus = sorted({(u,)*p+(v,)*q
                  for u in range(6,9) for v in range(1,u)
                  for p in range(1,7) for q in range(1,8-p)
                  if p+q >= 3 and p*u+q*v == N})
    for mu in mus:
        st,ex = screen(mu)
        grand.update(st)
        for h,obj in ex.items():
            first.setdefault(h,(mu,obj))
        print("mu",mu,"profiles",st["tested"],"doubled 5,6",st[5],st[6],
              "seconds",round(monotonic()-start,1),flush=True)
        if monotonic()-start > 185:
            break
    if monotonic()-start > 185:
        break
print("TOTAL",dict(grand),"first examples",first,flush=True)
```
