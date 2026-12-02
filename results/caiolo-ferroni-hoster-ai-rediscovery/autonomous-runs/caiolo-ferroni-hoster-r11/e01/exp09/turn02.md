```python
from math import comb, gcd

R = 50

def gammas(m):
    W, H, G = [1], [[1]], [[]]
    for r in range(1, R+1):
        W = [a + (1+m*k)*b
             for k,(a,b) in enumerate(zip([0]+W, W+[0]))]
        delta = [0]*(r+2)
        for k,h in enumerate(H):
            d = r-k
            c = W[k] if d % 2 else -W[k]
            for i,v in enumerate(h):
                z = c*v
                delta[i] += z
                delta[i+d+1] -= z
        h, acc = [], 0
        for v in delta[:r+1]:
            acc += v
            h.append(acc)
        h[r] += (-1)**r
        assert h.pop() == 0 and h == h[::-1]
        H.append(h)
        n, g = r-1, []
        for i in range(n//2+1):
            g.append(h[i]-sum(a*comb(n-2*j,i-j) for j,a in enumerate(g)))
        G.append(g)
    return G

def newton_rows(samples, r):
    # deg_m Gamma_r <= r-1: W(r,0)=1 and deg_m W(r,k)<=r-k for k>=1.
    # Row j is the t-coefficient vector of Delta_m^j Gamma_r evaluated at m=3.
    a = [samples[i][r] for i in range(r+1)]
    rows = []
    for _ in range(r):
        rows.append(a[0])
        a = [[y-x for x,y in zip(u,v)] for u,v in zip(a,a[1:])]
    assert not any(a[0])
    return rows

def project(rows,p,q):
    # q^d Gamma(-p/q), or the sign at -infinity for (p,q)=(1,0).
    d = len(rows[0])-1
    weights = [(-p)**j*q**(d-j) for j in range(d+1)]
    return [sum(c*w for c,w in zip(row,weights)) for row in rows]

def common_sign(rows,p,q,s):
    d = len(rows[0])-1
    weights = [(-p)**j*q**(d-j) for j in range(d+1)]
    for i,row in enumerate(rows):
        v = s*sum(c*w for c,w in zip(row,weights))
        if v < 0 or (i == 0 and v == 0):
            return False
    return True

def separators(rows,r):
    # Each accepted sign holds for every integer m>=3 since binom(m-3,j)>=0.
    d = len(rows[0])-1
    assert common_sign(rows,0,1,1)
    points, s = [(0,1)], -1
    for e in range(-2*r-2,17):
        for a in range(16,32):
            p, q = a << max(e,0), 16 << max(-e,0)
            g = gcd(p,q)
            p,q = p//g,q//g
            if common_sign(rows,p,q,s):
                points.append((p,q))
                s = -s
                if len(points) == d+1:
                    return points
    if common_sign(rows,1,0,s):
        points.append((1,0))
    return points

samples = [gammas(m) for m in range(3,R+4)]
graphic = gammas(1)
assert graphic[7] == [5040,147518,416724,85680]
for family, start in [('all integer m>=3',6),('m=1',8)]:
    passed, inconclusive = [], []
    for r in range(start,R+1):
        rows = newton_rows(samples,r) if start == 6 else [graphic[r]]
        d = len(rows[0])-1
        pts = separators(rows,r)
        if len(pts) == d+1:
            passed.append(r)
        else:
            inconclusive.append((r,len(pts)-1,d))
        if r == 6 and start == 6:
            for p,q in [(0,1),(1,4),(1,0)]:
                print("rank 6 Newton coefficients at (p,q) =", (p,q),
                      project(rows,p,q), flush=True)
    print(family, "ranks certified:", passed,
          "inconclusive (rank,sign changes,degree):", inconclusive, flush=True)
```
