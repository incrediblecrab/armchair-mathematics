```python
from itertools import combinations, combinations_with_replacement
from math import isqrt
from fractions import Fraction
import numpy as np

K, L = 10000, 24

def polygon(m):
    # Intersect consecutive unit-circle tangents; round first-quadrant
    # coordinates outward. Verify the resulting hull by exact edge distances.
    normals = [(2*m*i, m*m-i*i, m*m+i*i) for i in range(m, -1, -1)]
    points = set()
    for (a,b,h), (c,d,k) in zip(normals, normals[1:]):
        det = a*d-b*c
        assert det > 0
        x = (K*(h*d-b*k)+det-1)//det
        y = (K*(a*k-h*c)+det-1)//det
        points.update((s*x,t*y) for s in (-1,1) for t in (-1,1))
    points = sorted(points)
    def half(seq):
        chain = []
        for x,y in seq:
            while len(chain) >= 2:
                (a,b),(c,d) = chain[-2:]
                if (c-a)*(y-b) > (d-b)*(x-a):
                    break
                chain.pop()
            chain.append((x,y))
        return chain
    H = half(points)[:-1] + half(reversed(points))[:-1]
    for (x,y),(a,b) in zip(H,H[1:]+H[:1]):
        det = x*b-y*a
        assert det > 0 and det**2 >= K*K*((a-x)**2+(b-y)**2)
    return np.array(H,dtype=np.int64)

def test(p,q,m):
    G = polygon(m)
    dx,dy = (G[:,None,:]-G[None,:,:]).transpose(2,0,1)
    def prepare(k):
        T = np.array(list(combinations_with_replacement(range(len(G)),k)))
        S,inv = np.unique(abs(G[T].sum(axis=1)), axis=0, return_inverse=True)
        i,j = np.array(list(combinations(range(k),2))).T
        return S,inv.ravel(),T[:,i],T[:,j]
    X,ix,xi,xj = prepare(p)
    Y,iy,yi,yj = prepare(q)
    def grouped(reward,inv,i,j,n):
        best = np.zeros(n,dtype=np.int64)
        np.maximum.at(best,inv,reward[i,j].sum(axis=1))
        return best
    beta = p*q
    upper = []
    for j in range(L+1):
        rad = (L*dx)**2 + (j*dy)**2
        def ceil_reward(n):
            z = int(n)*K**2
            r = isqrt(z)
            return r + (r*r < z)
        reward = np.array([[ceil_reward(n) for n in row] for row in rad])
        A = grouped(reward,ix,xi,xj,len(X))
        B = grouped(reward,iy,yi,yj,len(Y))
        YT = Y.T.copy()
        value = 0
        for start in range(0,len(X),24):
            sl = slice(start,start+24)
            scores = (X[sl]*[L,j]) @ YT
            scores += A[sl,None]
            scores += B
            value = max(value,int(scores.max()))
        upper.append(value)
    assert upper[0] == L*K**2*beta
    # h(t) = max <diag(1,t), U^T M V> is convex. On each interval
    # [j/L,(j+1)/L] the chord of the upper bounds gives
    # h(t) <= (a+b*t)/(L*K^2) <= sqrt(a^2+b^2)*sqrt(1+t^2)/(L*K^2).
    ratios = []
    for j,(u,v) in enumerate(zip(upper,upper[1:])):
        a,b = (j+1)*u-j*v, L*(v-u)
        ratios.append(Fraction(a*a+b*b,(L*K**2*beta)**2))
    start = max((j+1 for j,r in enumerate(ratios) if r >= 1),default=0)
    print("cores", (p,q), "polygon vertices", len(G), "beta", beta,
          "endpoint upper numerators (denominator L*K^2):", upper, flush=True)
    if start < L:
        worst = max(range(start,L),key=ratios.__getitem__)
        print("certified entire singular-ratio interval", (Fraction(start,L),1),
              "worst squared normalized upper", ratios[worst],
              "on interval", (Fraction(worst,L),Fraction(worst+1,L)), flush=True)
    else:
        print("no certified tail; individual squared upper ratios:", ratios, flush=True)

test(2,3,18)
test(3,4,10)
```
