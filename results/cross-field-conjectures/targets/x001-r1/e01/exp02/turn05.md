```python
from fractions import Fraction as F
from functools import lru_cache
from itertools import combinations, combinations_with_replacement
from math import isqrt
import numpy as np

def test(p, q, R):
    T, K = 98304, 10**6
    beta = p*q
    den = T*K*R**2
    G = np.array([(a,b) for a in range(-R,R+1) for b in range(-R,R+1)
                  if a*a+b*b == R*R], dtype=np.int64)
    dx,dy = (G[:,None,:]-G[None,:,:]).transpose(2,0,1)
    # Enclose sqrt(dx^2+t^2*dy^2) at the rank-one endpoint:
    # dx=0 gives an exact linear term; otherwise use the tangent in t^2.
    quad = [[F(int(b)**2, 2*R*abs(int(a))) if a else F(0)
             for a,b in zip(rowx,rowy)] for rowx,rowy in zip(dx,dy)]

    def prepare(k):
        V = np.array(list(combinations_with_replacement(range(len(G)), k)))
        S = abs(G[V].sum(axis=1))
        i,j = np.array(list(combinations(range(k),2))).T
        a,b = V[:,i],V[:,j]
        intercept = R*abs(dx[a,b]).sum(axis=1)
        slope = R*np.where(dx[a,b] == 0, abs(dy[a,b]), 0).sum(axis=1)
        curvature = [sum(quad[i][j] for i,j in zip(aa,bb)) for aa,bb in zip(a,b)]
        Z,ix = np.unique(S, axis=0, return_inverse=True)
        return S,intercept,slope,curvature,Z,ix.ravel(),a,b

    X,A,C,E,S,si,sa,sb = prepare(p)
    Y,B,D,H,Z,zi,za,zb = prepare(q)
    target = beta*R**2
    nonsat, count, Q = -1, 0, F(0)
    for i,(x,y) in enumerate(X):
        h0 = x*Y[:,0] + A[i] + B
        assert h0.max() <= target
        mask = h0 == target
        if (~mask).any():
            nonsat = max(nonsat, int(h0[~mask].max()))
        for j in np.flatnonzero(mask):
            assert y*Y[j,1] + C[i] + D[j] == 0
            Q = max(Q, E[i]+H[j])
            count += 1
    # sqrt(1+t^2) >= 1+(2/5)t^2 on [0,1].
    assert count and Q <= F(2*beta,5)
    # For all nonsaturators the cross term has slope <= pq and each
    # same-party pair has Lipschitz constant <= 2, in unscaled units.
    lip = p*q + p*(p-1) + q*(q-1)
    assert F(nonsat,R**2) + F(lip,T) <= beta
    print("cores", (p,q), "R", R, "rank-one saturators (absolute sums)", count,
          "max quadratic coefficient on saturators", Q,
          "largest nonsaturating intercept", F(nonsat,R**2),
          "certified [0,1/%d]" % T, flush=True)

    @lru_cache(None)
    def upper(j):
        z = (T*dx)**2 + (j*dy)**2
        def reward(n):
            n = int(n)*(K*R)**2
            r = isqrt(n)
            return r + (r*r != n)
        W = np.array([[reward(n) for n in row] for row in z], dtype=np.int64)
        def group(n, ix, a, b):
            out = np.zeros(n, dtype=np.int64)
            np.maximum.at(out, ix, W[a,b].sum(axis=1))
            return out
        a = group(len(S),si,sa,sb)
        b = group(len(Z),zi,za,zb)
        best = 0
        for start in range(0,len(S),32):
            sl = slice(start,start+32)
            scores = ((S[sl]*[T,j]) @ Z.T)*K + a[sl,None] + b
            best = max(best,int(scores.max()))
        return best

    # For every core tuple the exact unrestricted-auxiliary support is convex
    # in t; so is its maximum. Certify the chord against beta*sqrt(1+t^2).
    todo, certified, unresolved = [(1,T)], [], []
    while todo:
        j,k = todo.pop()
        u,v = upper(j), upper(k)
        a,b = k*u-j*v, T*(v-u)
        ratio2 = F(a*a+b*b, ((k-j)*den*beta)**2)
        if ratio2 < 1:
            certified.append((ratio2,j,k))
        elif k-j == 1:
            unresolved.append((j,k))
        else:
            mid = (j+k)//2
            todo.extend(((j,mid),(mid,k)))
    print("tilt diag(1,t), fixed grid axes, arbitrary unit auxiliaries:",
          "certified intervals above 1/T", len(certified),
          "worst (squared ratio upper, left numerator, right numerator)",
          max(certified, default=None), "endpoint denominator", T,
          "unresolved intervals", unresolved[:20], "unresolved count", len(unresolved),
          flush=True)

test(2,3,65)
test(3,4,5)
```
