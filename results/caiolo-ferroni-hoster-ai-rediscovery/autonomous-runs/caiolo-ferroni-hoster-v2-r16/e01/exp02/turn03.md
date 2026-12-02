```python
from itertools import accumulate
from math import comb, factorial

def chow(r, m):
    B, w = [[1]], [1]
    for i in range(1, r + 1):
        a = 1 + (i - 1)*m
        w = [a*v + u for v, u in zip(w + [0], [0] + w)]
        delta = [0]*(i + 1)
        for j, b in enumerate(B):
            if i - j >= 2:
                for k, c in enumerate(b):
                    v = w[j]*c
                    delta[k + 1] += v
                    delta[k + i - j] -= v
        B.append(list(accumulate(delta[:-1])))
    h = [0]*r
    for v, b in zip(w, B):
        for k, c in enumerate(b):
            h[k] += v*c
    assert h == h[::-1] and h[0] == w[0]
    return h

def interpolate(vals):
    # Recover ordinary integer coefficients from values at 0,1,...,D.
    dif, c = list(vals), []
    for k in range(len(vals)):
        v, rem = divmod(dif[0], factorial(k))
        assert not rem
        c.append(v)
        dif = [y-x for x,y in zip(dif,dif[1:])]
    p = []
    for k in reversed(range(len(c))):
        p = [u-k*v for u,v in zip([0]+p,p+[0])]
        p[0] += c[k]
    return p

def det(A):
    A = [row[:] for row in A]
    sign, last, n = 1, 1, len(A)
    for k in range(n-1):
        if not A[k][k]:
            j = next((i for i in range(k+1,n) if A[i][k]), None)
            if j is None:
                return 0
            A[k], A[j] = A[j], A[k]
            sign = -sign
        pivot = A[k][k]
        for i in range(k+1,n):
            v = A[i][k]
            for j in range(k+1,n):
                A[i][j] = (pivot*A[i][j] - v*A[k][j]) // last
        last = pivot
    return sign*A[-1][-1]

def hermite_char(h):
    # B=Bez(h,1), D=Bez(h,h'), with convention
    # Bez(p,q)(x,y)=(p(x)q(y)-p(y)q(x))/(x-y).
    # B Hermite B = D: in the root evaluation basis this reduces
    # to diag(h'(root)) squared. The identity extends to repeated roots.
    n = len(h)-1
    B = [[h[i+j+1] if i+j<n else 0 for j in range(n)] for i in range(n)]
    B2 = [[sum(x*y for x,y in zip(row,col)) for col in B] for row in B]
    hp = [i*h[i] for i in range(1,n+1)] + [0]
    D = [[0]*n for _ in range(n)]
    for i in range(1,n+1):
        for j in range(i):
            v = h[i]*hp[j] - h[j]*hp[i]
            for k in range(i-j):
                D[i-1-k][j+k] += v
    def pencil(z):
        return det([[a+z*b for a,b in zip(u,v)] for u,v in zip(D,B2)])
    c = interpolate([pencil(z) for z in range(n+1)])
    assert c[-1] == h[-1]**(2*n) and sum(c[j]*(-1)**j for j in range(n+1)) == pencil(-1)
    return c  # ascending in z, equals h[-1]^(2n) det(zI + Hermite)

for r in range(6,11):
    n = r-1
    # h_i has degree <= n in m: rank drops telescope, and the final
    # drop to corank zero saves a degree from the factor (t+1).
    # Each entry in the pencil has degree <=2n, hence det degree <=2n^2.
    bound = 2*n*n
    rows = [hermite_char(chow(r,1+s)) for s in range(bound+2)]
    stats = []
    for j in range(n+1):
        p = interpolate([row[j] for row in rows[:-1]])
        assert sum(v*(bound+1)**k for k,v in enumerate(p)) == rows[-1][j]
        stats.append((max(k for k,v in enumerate(p) if v),
                      sum(v<0 for v in p), p[0]>0))
    print("r", r, "ascending z degrees in s=m-1:", [d for d,_,_ in stats],
          "negative monomial coefficients:", [a for _,a,_ in stats],
          "all constants positive:", all(b for _,_,b in stats), flush=True)

for r, pts in [(6,[(0,1),(1,4),(1,0)]),(8,[(0,1),(1,8),(1,1),(1,0)])]:
    gs = []
    for s in range(r+1):
        h = chow(r,1+s)
        g = []
        for k in range((r-1)//2+1):
            g.append(h[k])
            for i in range(r-2*k):
                h[k+i] -= g[-1]*comb(r-1-2*k,i)
        assert not any(h)
        gs.append(g)
    d = len(gs[0])-1
    for a,b in pts:
        vals = [sum(c*(-a)**k*b**(d-k) for k,c in enumerate(g)) for g in gs]
        p = interpolate(vals[:-1])
        assert sum(c*r**k for k,c in enumerate(p)) == vals[-1]
        print("r",r,"point (-a,b)",(a,b),"cleared gamma evaluation ascending in m-1:",p)
```
