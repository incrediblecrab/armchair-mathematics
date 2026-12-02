```python
from functools import cache
from math import comb, gcd
from time import monotonic
import sympy as sp

R = 56
start = monotonic()

@cache
def gammas(m):
    c, T, rows = [1], [[1]], [None]
    for r in range(1, R + 1):
        a = 1 + (r - 1)*m
        c = [a*v + w for v, w in zip(c + [0], [0] + c)]
        delta = [0]*(r + 1)
        for k in range(r - 1):
            for i, v in enumerate(T[k]):
                b = c[k]*v
                delta[i + 1] += b
                delta[i + r - k] -= b
        row, s = [], 0
        for b in delta[:r]:
            s += b
            row.append(s)
        T.append(row)
        H = row.copy()
        for k in range(r):
            for i, v in enumerate(T[k]):
                H[i] += c[k]*v
        assert H == H[::-1] and H[0] == c[0]
        G = []
        for i in range((r-1)//2 + 1):
            v = H[i]
            G.append(v)
            n = r-1-2*i
            for j in range(n + 1):
                H[i+j] -= v*comb(n, j)
        assert not any(H)
        rows.append(tuple(G))
    return rows

def newton_rows(r, M):
    # Every chain loses at least one potential power of m on its last
    # positive-rank step to corank 0: c(j,0) has degree j-1.
    # Hence each gamma coefficient has degree at most r-1 in m.
    a = [gammas(M+j)[r] for j in range(r+1)]
    D = []
    while len(a) > 1:
        D.append(a[0])
        a = [tuple(y-x for x,y in zip(u,v)) for u,v in zip(a,a[1:])]
    assert not any(a[0])
    return D

def grid(r, subdivisions=12):
    d = (r-1)//2
    pts = []
    for e in range(-r-4, 17):
        for j in range(subdivisions, 2*subdivisions):
            p = j << max(e, 0)
            q = subdivisions << max(-e, 0)
            h = gcd(p, q)
            p, q = p//h, q//h
            w = tuple((-p)**i * q**(d-i) for i in range(d+1))
            pts.append((p, q, w))
    return pts

def certificate(D, pts):
    # D[j] = Delta^j G(M,t). At integer m>=M, G(m,t) is the
    # sum of D[j](t)*binom(m-M,j), all binomial weights nonnegative.
    d = len(D[0])-1
    if not (D[0][0] > 0 and D[0][-1] > 0 and
            all(a[0] >= 0 and a[-1] >= 0 for a in D)):
        return None
    sep = []
    sign = -1
    for p,q,w in pts:
        if sign*sum(x*y for x,y in zip(D[0],w)) <= 0:
            continue
        if any(sign*sum(x*y for x,y in zip(a,w)) < 0 for a in D[1:]):
            continue
        sep.append((-p,q))
        if len(sep) == d-1:
            return sep  # 0 and -infinity supply the two exterior signs
        sign = -sign
    return None

assert gammas(1)[7] == (5040,147518,416724,85680)
cutoffs, missing = {}, []
t = sp.Symbol("t")
for r in range(6,R+1):
    pts = grid(r)
    for M in (3,4,6,8,12,16,24,32,48,64,96,128):
        D = newton_rows(r,M)
        sep = certificate(D,pts)
        if sep is not None:
            break
    else:
        missing.append(r)
        print("No common separator certificate at rank",r,flush=True)
        continue
    for m in [1, *range(3,M)]:
        g = gammas(m)[r]
        if certificate([g],pts) is None:
            P = sp.Poly.from_list(g[::-1],gens=t,domain=sp.ZZ)
            iv = P.intervals(sup=0)
            if sum(n for _,n in iv) != P.degree():
                print("CANDIDATE",r,m,"G ascending",g,"all real intervals",P.intervals(),flush=True)
                raise SystemExit
    cutoffs[r] = M
    if r in (6,8,12,20,30,40,50,56):
        print("rank",r,"uniform integer tail starts",M,
              "separators (numerator,denominator)",sep if r<=12 else len(sep),
              "elapsed",round(monotonic()-start,1),flush=True)
    if r == 6:
        print("rank 6: Newton differences of 4*G(m,-1/2) at m=3:",
              [4*a[0]-2*a[1]+a[2] for a in newton_rows(6,3)],flush=True)
print("All m=1 and all integer m>=3 certified at ranks",sorted(cutoffs))
print("Tail cutoffs by rank:",cutoffs,"unresolved ranks:",missing)
```
