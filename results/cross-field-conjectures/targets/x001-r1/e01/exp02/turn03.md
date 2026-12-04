```python
from itertools import combinations, combinations_with_replacement
from math import isqrt
from fractions import Fraction
import numpy as np

K = 10000

def outer_polygon(m):
    # Rational polygon containing the entire unit disk; vertices have denominator K.
    L = K + (K + 2*m*m - 1)//(2*m*m) + 2
    octant = []
    for i in range(m):
        a, b, h = m*m-i*i, 2*m*i, m*m+i*i
        if b >= a:
            break
        octant.append(((L*a+h-1)//h, (L*b+h-1)//h))
    z = isqrt(L*L//2) + 1
    octant.append((z, z))
    points = sorted({(sx*x, sy*y) for a,b in octant for x,y in [(a,b),(b,a)]
                     for sx in (-1,1) for sy in (-1,1)})

    def half(seq):
        chain = []
        for x,y in seq:
            while len(chain) >= 2:
                (a,b),(c,d) = chain[-2:]
                if (c-a)*(y-b) - (d-b)*(x-a) > 0:
                    break
                chain.pop()
            chain.append((x,y))
        return chain

    H = half(points)[:-1] + half(reversed(points))[:-1]
    margins = []
    for (x,y),(a,b) in zip(H, H[1:]+H[:1]):
        det = x*b-y*a
        assert det > 0
        margins.append(det**2 - K**2*((a-x)**2+(b-y)**2))
    assert min(margins) >= 0  # Every supporting line is at distance >= K.
    return np.array(H, dtype=np.int64), min(margins)

def test(p, q, m):
    G, margin = outer_polygon(m)
    T = [np.array(list(combinations_with_replacement(range(len(G)), k)))
         for k in (p,q)]
    beta = p*q
    print("cores", (p,q), "polygon vertices", len(G), "min edge margin", margin,
          "core multiset pairs", len(T[0])*len(T[1]), flush=True)
    for d,e in [(2,1),(3,1),(4,3)]:
        w = (G[:,None,:]-G[None,:,:])*[d,e]
        N = (w*w).sum(axis=2)
        def ceil_root(n):
            n = int(n)*K**2
            r = isqrt(n)
            return r + (r*r != n)
        reward = np.array([[ceil_root(n) for n in row] for row in N], dtype=np.int64)

        def summaries(t):
            sums = np.abs(G[t].sum(axis=1))
            i,j = np.array(list(combinations(range(t.shape[1]),2))).T
            bias = reward[t[:,i],t[:,j]].sum(axis=1)
            s, inv = np.unique(sums, axis=0, return_inverse=True)
            best = np.zeros(len(s), dtype=np.int64)
            np.maximum.at(best, inv.ravel(), bias)
            return s, best

        X,A = summaries(T[0])
        Y,B = summaries(T[1])
        YT = Y.T.copy()
        upper = 0
        for start in range(0,len(X),24):
            sl = slice(start,start+24)
            scores = (X[sl]*[d,e]) @ YT
            scores += A[sl,None]
            scores += B[None,:]
            upper = max(upper,int(scores.max()))
        # The projection is separately linear in each core with auxiliaries
        # fixed, so the polygon maximum is attained on vertex tuples.
        # Absolute coordinate sums upper-bound the negative cross term;
        # reward rounds each independently optimized auxiliary upward.
        den = K*K
        print("D", (d,e), "all-planar-core projection upper", Fraction(upper,den),
              "squared threshold", beta**2*(d*d+e*e),
              "strictly excluded", upper**2 < den**2*beta**2*(d*d+e*e),
              flush=True)

test(2,3,20)
test(3,4,12)
```
