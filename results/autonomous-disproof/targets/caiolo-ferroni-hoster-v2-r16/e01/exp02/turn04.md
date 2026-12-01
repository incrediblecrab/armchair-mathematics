```python
from itertools import accumulate
from math import comb, factorial

R, K = 80, 160
C = [[comb(i, j) for j in range(i+1)] for i in range(K)]
fac = [factorial(i) for i in range(R+1)]

def gammas(m, limit):
    W, B, out = [1], [[1]], [None]
    for r in range(1, limit+1):
        a = 1 + (r-1)*m
        W = [a*v+u for v,u in zip(W+[0], [0]+W)]
        h, delta = [0]*r, [0]*(r+1)
        for j,b in enumerate(B):
            d = r-j
            for k,c in enumerate(b):
                v = W[j]*c
                h[k] += v
                if d > 1:
                    delta[k+1] += v
                    delta[k+d] -= v
        B.append(list(accumulate(delta[:-1])))
        h = [u+v for u,v in zip(h,B[-1])]
        assert h == h[::-1] and h[0] == W[0]
        g = []
        for k in range((r-1)//2+1):
            v = h[k]
            g.append(v)
            for i,c in enumerate(C[r-1-2*k]):
                h[k+i] -= v*c
        assert not any(h)
        out.append(tuple(g))
    return out

def at(p, n, q):
    # Sign at -n/2^q, no floating point.
    h = p[-1]
    shift = q
    for i in range(len(p)-2,-1,-1):
        h = -n*h + (p[i] << shift)
        shift += q
    return (h > 0) - (h < 0)

def chart(P, r):
    # P holds the coefficient polynomials in t for the different powers of s.
    d = len(P[0])-1
    if not all(p[0]>0 and p[-1]>0 for p in P):
        return None
    P = [P[0], *P[:0:-1]]
    start = min((p[0].bit_length() - abs(p[1]).bit_length()
                 for p in P if p[1]), default=-r) - 3
    for k in (3, 5, 7):
        pts, want = [], -1
        for e in range(start, 2*r.bit_length()+8):
            for a in range(1<<k, 2<<k):
                n, q = a << max(e-k,0), max(k-e,0)
                if all(at(p,n,q) == want for p in P):
                    pts.append((n,q))
                    want = -want
                    if len(pts) == d-1:
                        # The final sign, at -infinity, is (-1)^d.
                        return pts
    return None

def in_parameter(table, r, offset):
    # Gamma(t;offset+s) = sum_i s^i P_i(t).
    # w(i,j) has degree <= i-j, and w(i,0) has degree <= i-1.
    # Every chain terminates at corank 0, so degree <= r-1 suffices.
    rows = [table[offset+s][r] for s in range(r)]
    newton = []
    for k in range(r):
        first = []
        for v in rows[0]:
            a,b = divmod(v,fac[k])
            assert b == 0
            first.append(a)
        newton.append(first)
        rows = [tuple(y-x for x,y in zip(u,v)) for u,v in zip(rows,rows[1:])]
    ordinary = []
    for col in zip(*newton):
        p = [col[-1]]
        for k in range(r-2,-1,-1):
            p = [col[k]-k*p[0]] + [x-k*y for x,y in zip(p,p[1:])] + [p[-1]]
        ordinary.append(p)
    P = list(zip(*ordinary))
    extra = tuple(sum(c*r**k for k,c in enumerate(col)) for col in ordinary)
    assert extra == table[offset+r][r]
    return P

G = gammas(1,K)
assert G[7] == tuple(14*v for v in (360,10537,29766,6120))
graph_miss = [r for r in range(8,K+1) if chart([G[r]],r) is None]
print("K_n, n=9..%d, inconclusive ranks:" % (K+1), graph_miss, flush=True)

T = {1:G}
T.update((m,gammas(m,R)) for m in range(2,R+4))
ok1, ok3, missed = [], [], []
for r in range(6,R+1):
    for offset,ok in ((1,ok1),(3,ok3)):
        pts = chart(in_parameter(T,r,offset),r)
        if pts is not None:
            ok.append(r)
            if r in (6,8,32,64,80):
                print("rank",r,"all real m >=",offset,"finite interior separators (-n/2^q)",pts,flush=True)
            break
    else:
        missed.append(r)
print("All real m>=1 certified, ranks:",ok1)
print("Additional ranks certified for all real m>=3:",ok3)
print("Uniform charts inconclusive:",missed)
```
