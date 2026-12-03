```python
from collections import Counter
from functools import cache
from itertools import permutations
from math import comb, factorial
import numpy as np
import sympy as sp

q, t, y = sp.symbols("q t y")

def numerator(mu, lam):
    n = sum(mu)
    A = sum(comb(a, 2) for a in mu)
    L = n + sum(i*a for i, a in enumerate(mu))
    rows = [sum(a > j for a in mu) for j in range(mu[0])]
    cells = [(i,j) for i in reversed(range(len(rows))) for j in range(rows[i])]
    index = {c: u for u, c in enumerate(cells)}
    delta = (3,2,1,0)
    target = Counter()
    for p in permutations(delta):
        content = tuple(l+d-e for l,d,e in zip(lam,delta,p))
        if min(content) >= 0:
            target[content] += (-1)**sum(p[i] < p[j] for i in range(4) for j in range(i+1,4))

    attacks, vertical, triples = [], [], []
    for u,(i,j) in enumerate(cells):
        attacks.append([v for v,(a,b) in enumerate(cells[:u])
                        if a == i or (a == i+1 and b > j)])
        w = index.get((i-1,j))
        if w is not None:
            vertical.append((u,w,1+sum(d > j for d in rows[i+1:])))
        for b in range(j+1,rows[i]):
            triples.append((u,index[i,b],w))

    # Each vector entry is one of the 2^n choices of barred cells.
    masks = np.arange(1 << n)
    bars = np.array([(masks >> u) & 1 for u in range(n)], dtype=np.int16)
    neg = bars.sum(axis=0, dtype=np.int16)
    even, odd = (neg % 2 == 0), (neg % 2 == 1)
    # Cells are indexed in reading order. Break positive ties forward,
    # barred ties backward, with barred a preceding unbarred a.
    keys = [[2*n*a + np.where(bars[u], n-1-u, n+u) for a in range(4)]
            for u in range(n)]
    size = (A+1)*(L+1)
    flat = np.zeros(size, dtype=np.int64)
    word, content = [], [0]*4
    def visit(u):
        if u < n:
            for a in range(4):
                if any(word[v] == a for v in attacks[u]):
                    continue
                word.append(a)
                content[a] += 1
                visit(u+1)
                content[a] -= 1
                word.pop()
            return
        sign = target.get(tuple(content), 0)
        if not sign:
            return
        z = [keys[v][a] for v,a in enumerate(word)]
        maj = np.zeros_like(neg)
        td = neg.copy()
        for v,w,weight in vertical:
            maj += weight*(z[v] > z[w])
        for v,b,w in triples:
            U,V = z[v],z[b]
            if w is None:
                td += U < V
            else:
                W = z[w]
                td += ((U<V)&(V<W)) | ((V<W)&(W<U)) | ((W<U)&(U<V))
        tag = maj + (A+1)*td
        flat[:] += sign*(np.bincount(tag[even], minlength=size)
                        - np.bincount(tag[odd], minlength=size))
    visit(0)
    B = {(e % (A+1), e // (A+1)): int(v) for e,v in enumerate(flat) if v}
    assert B
    assert all(B.get((A-i,L-j),0) == (-1)**n*v for (i,j),v in B.items())
    diag = Counter()
    for (i,j),v in B.items():
        diag[i+j] += v
    assert not any(diag.values())  # J_mu(q,q) is a scalar times s_mu.
    return A,L,B

def test(mu,lam):
    n = sum(mu)
    A,L,B = numerator(mu,lam)
    K, d = A+1, n-1
    H = max(j for i,j in B)
    print("PAIR", mu, lam, "A,L,deg_t,terms =", A,L,H,len(B), flush=True)
    print("B =", sp.factor(sum(v*q**i*t**j for (i,j),v in B.items())), flush=True)

    @cache
    def kernel(a,b):
        # d! times binom(d+a*k+b,d), in ascending powers of y=k-K.
        c = [1]
        for s in range(1,d+1):
            v = a*K+b+s
            c = [x*v+z*a for x,z in zip(c+[0],[0]+c)]
        return c

    counts = Counter()
    zeros = []
    negatives = []
    example = None
    least = None
    for h in range(H+1):
        for r in range(A+1):
            c = [0]*(d+1)
            for (i,j),v in B.items():
                if j<h or (j==h and i<=r):
                    for m,x in enumerate(kernel(h-j,r-i)):
                        c[m] += v*x
            if not any(c):
                zeros.append((h,r))
                continue
            P = sp.Poly.from_list(c[::-1], gens=y, domain=sp.ZZ)
            counts["nonzero"] += 1
            counts["nonnegative shifted power coefficients"] += int(min(c)>=0)
            roots = P.intervals(inf=0, eps=sp.Rational(1,4)) if P.degree()>0 else []
            counts["nonzero polynomials with a root on y>=0"] += bool(roots)
            samples = {0}
            for (lo,hi),mult in roots:
                for z in (int(sp.floor(lo)),int(sp.ceiling(hi))):
                    samples.update(s for s in (z-1,z,z+1) if s>=0)
            for s in sorted(samples):
                val,rem = divmod(int(P.eval(s)),factorial(d))
                assert rem == 0
                if val<0:
                    negatives.append((K+s,h,r,h*(K+s)+r,val))
            if c[0]>0:
                record = (c[0]//factorial(d),h,r)
                least = record if least is None else min(least,record)
            if example is None and h>0 and P.degree()>0:
                example = (h,r,sp.factor(P.as_expr()/factorial(d)))
    print("offsets =", (H+1)*(A+1), "identically zero =", len(zeros),
          "zero offsets =", zeros, flush=True)
    print("sign certificates =", dict(counts), "negative witnesses (k,h,r,degree,value) =",
          negatives, flush=True)
    print("least positive at k=K (value,h,r) =", least,
          "example (h,r,polynomial in y=k-K) =", example, flush=True)

test((4,3,2),(3,3,2,1))
test((5,3,2),(3,3,3,1))
```
