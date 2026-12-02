```python
from math import comb, lcm
from itertools import accumulate
from time import monotonic

def pg_rows(q, limit):
    # Theorem 4.1, grouped by the last interval of rank j.
    H, gaussian = [[1]], [1]
    mob = [q**comb(j, 2) for j in range(limit+1)]
    for n in range(1, limit+1):
        gaussian = [1]+[gaussian[j-1]+q**j*gaussian[j]
                        for j in range(1,n)]+[1]
        delta = [0]*(n+1)
        delta[0], delta[1] = mob[n], -mob[n]
        for j in range(2,n+1):
            w = gaussian[j]*mob[j]
            for k, c in enumerate(H[n-j]):
                a = w*c
                delta[k+1] += a
                delta[k+j] -= a
        h = list(accumulate(delta))[:-1]
        assert h == h[::-1] and h[0] == mob[n]
        H.append(h)
        yield h

def gamma(h):
    m = len(h)-1
    g = []
    for i in range(m//2+1):
        g.append(h[i]-sum(c*comb(m-2*j,i-j) for j,c in enumerate(g)))
    assert min(g)>0
    return g

def variations(a):
    prev, v = 0, 0
    for c in a:
        if c:
            sign = 1 if c>0 else -1
            v += prev == -sign
            prev = sign
    return v

def isolate(g):
    # t=-z/(1-z) takes (0,1) bijectively to the negative real axis.
    # Bernstein coefficients of (1-z)^d Gamma(-z/(1-z)).
    d = len(g)-1
    bi = [comb(d,i) for i in range(d+1)]
    L = lcm(*bi)
    C = [(-1)**i*c*(L//b) for i,(c,b) in enumerate(zip(g,bi))]
    stack = [(C,0)]
    roots = depth = 0
    while stack:
        b, k = stack.pop()
        depth = max(k,depth)
        v = variations(b)
        if v < 2:
            roots += v  # Descartes: 0 or 1 is exact on the open interval.
            continue
        if k >= 80:
            return None, depth
        left, right = [], []
        for j in range(d,-1,-1):
            left.append(b[0] << j)
            right.append(b[-1] << j)
            if j:
                b = [s+t for s,t in zip(b,b[1:])]
        roots += (left[-1] == 0)  # Count a split-point zero just once.
        stack.extend(((left,k+1),(right[::-1],k+1)))
    return roots, depth

start = monotonic()
limit = 220
streams = {q: pg_rows(q,limit) for q in (2,3)}
maxdepth = {2:0,3:0}
first = 49
for r in range(1,limit+1):
    for q,stream in streams.items():
        h = next(stream)
        if r == 5:
            assert h == ({2:[1024,7968,14788,7968,1024],
                          3:[59049,343278,582858,343278,59049]}[q])
        if r < first:
            continue
        g = gamma(h)
        count, depth = isolate(g)
        d = len(g)-1
        maxdepth[q] = max(maxdepth[q],depth)
        if count != d:
            from sympy import Poly, Symbol, oo
            G = Poly.from_list(g[::-1],Symbol("t"),domain="ZZ")
            S = G.sqf_part()
            exact = S.count_roots(-oo,0)
            print("exception: rank,q,deg Gamma,deg sqf,negative roots of sqf:",
                  r,q,d,S.degree(),exact,flush=True)
            if exact < S.degree():
                print("COUNTEREXAMPLE PG(%d,%d)"%(r-1,q),
                      "square-free Gamma descending:",S.all_coeffs(),
                      "H ascending:",h,flush=True)
                raise SystemExit
    if r >= first and r%16 == 0:
        print("certified through rank",r,"both q; max dyadic depths",maxdepth,
              "seconds",round(monotonic()-start,1),flush=True)
    if monotonic()-start>210:
        break
print("Last rank",r,"for q=2,3; new ranks started at",first,flush=True)
```
