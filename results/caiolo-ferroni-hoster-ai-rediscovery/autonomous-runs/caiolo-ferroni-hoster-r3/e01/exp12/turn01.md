```python
from math import comb, gcd, lcm
from itertools import accumulate
from fractions import Fraction

def variations(a):
    s = [v > 0 for v in a if v]
    return sum(i != j for i, j in zip(s, s[1:]))

def isolate(g):
    # z = -s/(1-s) maps 0<s<1 bijectively to the negative axis.
    # These are Bernstein coefficients of (1-s)^d R(-s/(1-s)).
    d = len(g) - 1
    c = [comb(d, k) for k in range(d + 1)]
    L = lcm(*c)
    a = [(-1)**k * v * (L // c[k]) for k, v in enumerate(g)]
    stack = [(a, 0, 0)]
    roots = []
    while stack:
        a, h, j = stack.pop()
        v = variations(a)
        if v == 0:
            continue
        if v == 1:
            roots.append((j, j+1, 2**h))
            continue
        if h >= 90:
            return None
        # Exact midpoint subdivision, both children scaled by 2^d.
        left, right = [], []
        for i in range(d, -1, -1):
            left.append(a[0] << i)
            right.append(a[-1] << i)
            if i:
                a = [x+y for x, y in zip(a, a[1:])]
        if left[-1] == 0:
            roots.append((2*j+1, 2*j+1, 2**(h+1)))
        stack.append((left, h+1, 2*j))
        stack.append((right[::-1], h+1, 2*j+1))
    return sorted(roots, key=lambda a: Fraction(a[0], a[2]))

def search(q, N):
    # Theorem 4.1 grouped by penultimate subspace; |mu_d| = q^binom(d,2).
    H, row = [[1]], [1]
    mu = [q**comb(i, 2) for i in range(N+1)]
    qp = [q**j for j in range(N+1)]
    total = 0
    for n in range(1, N+1):
        row = [1]+[row[j-1]+qp[j]*row[j] for j in range(1,n)]+[1]
        delta = [0]*(n+1)
        for j in range(n-1):
            a = row[j]*mu[n-j]
            for i, b in enumerate(H[j]):
                w = a*b
                delta[i+1] += w
                delta[i+n-j] -= w
        h = list(accumulate(delta))[:n]
        h[0] += mu[n]
        assert h == h[::-1] and h[-1] == mu[n]
        H.append(h)
        d = (n-1)//2
        g = []
        for k in range(d+1):
            g.append(h[k]-sum(b*comb(n-1-2*i,k-i) for i,b in enumerate(g)))
        assert all(b > 0 for b in g)
        scaled = [b*qp[k] for k,b in enumerate(g)]
        content = gcd(*scaled)
        R = [b//content for b in scaled]
        roots = isolate(R)
        if roots is None or len(roots) != d:
            import sympy as sp
            z = sp.Symbol("z")
            f = sp.Poly.from_list(R[::-1], z, domain=sp.ZZ)
            counts = [(p.degree(), m, int(p.count_roots(-sp.oo,0)))
                      for p,m in f.sqf_list()[1]]
            print("Sturm check: q, rank, (sqf degree,multiplicity,negative count)",
                  q,n,counts,flush=True)
            if sum(m*c for _,m,c in counts) != d:
                print("COUNTEREXAMPLE q,rank,H ascending,primitive R ascending:",
                      q,n,h,R,flush=True)
                return False
        if (q,n) == (2,9):
            print("Example q=2 r=9: primitive R ascending =",R,
                  "; isolators (l,h,b) for s in (l/b,h/b), or equal for point =",roots,
                  flush=True)
        total += d
        if n == N or (q == 2 and n % 32 == 0):
            print("q =",q,"all ranks 1..",n,"passed;",
                  total,"negative gamma roots counted with multiplicity",flush=True)
    return True

for q,N in [(2,128),(3,72),(4,56),(5,48),(7,40),(8,40),(9,40),(11,32),(13,32),(16,32)]:
    if not search(q,N):
        break
```
