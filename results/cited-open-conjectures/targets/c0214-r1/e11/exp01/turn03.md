```python
from collections import Counter
from functools import cache
from math import comb
import sympy as sp

x = sp.Symbol("x")
N = 8

# After trimming empty boundary rows, put h = number of rows. If mu_h > 0,
# subtract mu_h from every part of both partitions, translating the cells.
# Now (h,h) is present. Its distance from (1,lambda_1) is lambda_1-1,
# so connectedness implies lambda_1 <= number of cells.
parts = [tuple(j for j in range(N, 0, -1) if m >> (j-1) & 1)
         for m in range(1 << N)]
def diagram(lam):
    return frozenset((i,j) for i,a in enumerate(lam, 1)
                     for j in range(i,i+a))
ds = {p: diagram(p) for p in parts}

def connected(P):
    seen = {next(iter(P))}
    todo = list(seen)
    while todo:
        i,j = todo.pop()
        for v in ((i-1,j),(i+1,j),(i,j-1),(i,j+1)):
            if v in P and v not in seen:
                seen.add(v)
                todo.append(v)
    return len(seen) == len(P)

def trim(v):
    while v and v[-1] == 0:
        v.pop()
    return tuple(v)

# Independent ideal-zeta computation; also used on disconnected deletions.
@cache
def kernel(P, e):
    cells = sorted(P)
    m = len(cells)
    mark = 1 << cells.index(e)
    pred = [sum(1 << k for k,(r,c) in enumerate(cells)
                if (r == i and c < j) or (c == j and r < i))
            for i,j in cells]
    ideals = [s for s in range(1 << m)
              if all(not (s >> k & 1) or s & u == u
                     for k,u in enumerate(pred))]
    lo = [s for s in ideals if not s & mark]
    hi = [s for s in ideals if s & mark]
    proper = [[k for k,t in enumerate(lo) if s != t and s & t == s]
              for s in lo]
    before = [[k for k,t in enumerate(hi) if s & t == t] for s in hi]
    def left_solve(M):
        for i in reversed(range(len(lo))):
            for k in proper[i]:
                for j,v in enumerate(M[k]):
                    M[i][j] -= v
        return M
    H = left_solve([[int(s & t == s) for t in hi] for s in lo])
    q = []
    for _ in range(m+1):
        if not any(map(any,H)):
            return trim(q)
        q.append(H[0][-1])
        G = left_solve([[sum(row[k] for k in ids) for ids in before]
                        for row in H])
        H = [[a-b for a,b in zip(u,v)] for u,v in zip(H,G)]
    raise AssertionError("nonterminating kernel")

@cache
def good(q):
    d = len(q)-1
    B = tuple(sum(q[i]*comb(d-i,j-i) for i in range(j+1))
              for j in range(d+1))
    if all(b >= 0 for b in B):
        return True
    f = sp.Poly.from_list(q[::-1], x, domain=sp.ZZ)
    for endpoint, factor in ((0,x),(1,1-x)):
        g = sp.Poly(factor, x, domain=sp.ZZ)
        while f.eval(endpoint) == 0:
            f = f.exquo(g)
    roots = f.intervals(inf=0, sup=1)
    return f.eval(0) > 0 and not any(mult % 2 for _,mult in roots)

def check(P, e, corners):
    n = len(corners)
    full = (1 << n)-1
    K = {}
    for s in range(1,full+1):
        deleted = {v for j,v in enumerate(corners) if s >> j & 1}
        K[s] = kernel(P-deleted,e)
    @cache
    def step(t,a):
        v = [0]*len(P)
        s = t
        while True:
            sign = (-1)**(s.bit_count() & 1)
            for i,c in enumerate(K[s | a]):
                v[i] += sign*c
            if s == 0:
                return trim(v)
            s = (s-1) & t
    def works(order):
        t = 0
        for j in order:
            a = 1 << j
            if not good(step(t,a)):
                return False
            t |= a
        return True
    f, r = works(range(n)), works(reversed(range(n)))
    if f or r:
        return True
    reachable = {0}
    for t in range(full):
        if t in reachable:
            for j in range(n):
                a = 1 << j
                if not t & a and good(step(t,a)):
                    reachable.add(t|a)
    return full in reachable

counts = Counter()
fail = []
for lam in parts:
    h = len(lam)
    if not h:
        continue
    for mu in parts:
        if len(mu) >= h or any(b >= a for a,b in zip(lam,mu)):
            continue
        m = sum(lam)-sum(mu)
        if not 1 <= m <= N:
            continue
        P = ds[lam]-ds[mu]
        if not connected(P):
            continue
        assert (h,h) in P and lam[0] <= m
        e = (1,lam[0])
        counts[m,"cores"] += 1
        for side,d in (("min",-1),("max",1)):
            C = sorted((i,j) for i,j in P-{e}
                       if (i+d,j) not in P and (i,j+d) not in P)
            if not check(P,e,C):
                counts[m,"failed boundaries"] += 1
                fail.append((m,lam,mu,side,C))
for m in range(1,N+1):
    print("cells",m,"translation-normalized cores",counts[m,"cores"],
          "failed boundaries",counts[m,"failed boundaries"])
for item in fail:
    print("obstruction",item)
```
