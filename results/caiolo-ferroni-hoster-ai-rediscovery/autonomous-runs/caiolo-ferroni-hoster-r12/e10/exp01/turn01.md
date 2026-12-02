```python
from itertools import combinations, product
from functools import cache
from math import comb, factorial
from collections import Counter
from fractions import Fraction

# A core flat is encoded by six edge bits followed by four line-point bits.
edges = list(combinations(range(4), 2))
def graphic_rank(mask):
    blocks = [{i} for i in range(4)]
    for i, (a, b) in enumerate(edges):
        if mask >> i & 1:
            u = next(B for B in blocks if a in B)
            v = next(B for B in blocks if b in B)
            if u != v:
                blocks.remove(u)
                blocks.remove(v)
                blocks.append(u | v)
    return 4 - len(blocks)
K = {m: graphic_rank(m) for m in range(64)}
K = {m: j for m, j in K.items()
     if all(graphic_rank(m | (1 << i)) > j for i in range(6) if not m >> i & 1)}
L = {0: 0, 1: 1, 2: 1, 4: 1, 8: 1, 15: 2}
rank = {a | (b << 6): i+j for a, i in K.items() for b, j in L.items()}
top = 1023
core = sorted(rank, key=rank.get)
below = {a: [b for b in core if b & a == b] for a in core}
cod = {a: 5-rank[a] for a in core}
coat = [a for a in core if cod[a] == 1]
def kind(a):
    if (a & 63) == 63:
        return 'L'
    return 'P' if (a & 63).bit_count() == 2 else 'T'
assert len(core) == 90 and Counter(map(kind, coat)) == {'T': 4, 'P': 3, 'L': 4}
assert all((cod[a & b] >= 3) == (a != b and kind(a) == kind(b) == 'P')
           for a in coat for b in coat)

def add(u, v, n=1):
    return tuple(a+n*b for a, b in zip(u, v))

# Bottom row of A^{-1} for top flat (a, a Boolean set of size m)
# at prescribed rank j, keeping precisely the strict subflats of rank < j.
@cache
def B(a, m, j):
    if j == 0:
        assert (a, m) == (0, 0)
        return (1,)
    p = [0]*(j+1)
    for b in below[a]:
        for l in range(min(m, j-1-rank[b])+1):
            t = rank[b]+l
            gap = j-t
            mult = (-1)**(gap+1)*comb(m, l)
            for i, v in enumerate(B(b, l, t)):
                for h in range(gap+1):
                    p[i+h] += mult*v
    return tuple(p)

def gamma(p):
    n = len(p)-1
    assert list(p) == list(reversed(p))
    q = list(p)
    g = []
    for i in range(n//2+1):
        v = q[i]
        g.append(v)
        for h in range(n-2*i+1):
            q[i+h] -= v*comb(n-2*i, h)
    assert not any(q)
    return tuple(g)

def run(r, s):
    k = r+s-5
    p = [0]*r
    for a in core:
        for l in range(min(k, r-1-rank[a])+1):
            j = rank[a]+l
            gap = r-j
            # Z_gap - A_gap = (-1)^(gap+1) (1+...+x^(gap-1)).
            mult = (-1)**(gap+1)*comb(k, l)
            for i, v in enumerate(B(a, l, j)):
                for h in range(gap):
                    p[i+h] += mult*v
    base = gamma(p)
    @cache
    def delta(a, missing):
        m = k-missing
        q = B(a, m, r-1)
        for b in below[a]:
            l = r-1-rank[b]
            if 0 <= l <= m:
                q = add(q, B(b, l, r-1), -comb(m, l))
        return gamma(q)

    # First enumerate compatible subsets with no omitted Boolean elements.
    pure = [a for a in core if 1 <= cod[a] <= s]
    pure_profiles = Counter()
    def visit(avail, g, allowed, pairs_ok):
        counts = Counter(map(kind, allowed))
        pure_profiles[g, tuple(counts[t] for t in 'TLP'), pairs_ok] += 1
        for i, a in enumerate(avail):
            visit([b for b in avail[i+1:] if cod[a & b] >= s+2],
                  add(g, delta(a, 0)),
                  [b for b in allowed if cod[a & b]+1 >= s+2],
                  pairs_ok and cod[a]+2 >= s+2)
    visit(pure, base, coat if s == 2 else [], s == 2)
    dist = Counter()
    # Omitting just one Boolean element and taking the full core is incompatible
    # with every other candidate, for either s.
    dist[add(base, delta(top, 1))] += k
    falling = lambda n, t: factorial(n)//factorial(n-t)
    stir = ((1,), (0, 1), (0, 1, 1), (0, 1, 3, 1))
    steps = {}
    if s == 2:
        for t in 'TLP':
            weights = {delta(a, 1) for a in coat if kind(a) == t}
            assert len(weights) == 1
            steps[t] = weights.pop()
    for (g0, (T, Lc, P), pairs_ok), multiplicity in pure_profiles.items():
        if s == 1:
            dist[g0] += multiplicity
            continue
        for t, l, p in product(range(T+1), range(Lc+1), range(P+1)):
            g = add(add(add(g0, steps['T'], t), steps['L'], l), steps['P'], p)
            for q, partitions in enumerate(stir[p]):
                used = t+l+q
                if not partitions or used > k:
                    continue
                ways = (multiplicity * comb(T,t)*comb(Lc,l)*comb(P,p)
                        * partitions * falling(k,used))
                # Only distinct P-type coatoms may share a Boolean coordinate.
                # Pure Boolean pairs form a matching on the unused coordinates.
                left = k-used
                for h in range((left//2 if pairs_ok else 0)+1):
                    match = falling(left, 2*h)//(2**h*factorial(h))
                    dist[add(g, delta(top, 2), h)] += ways*match
    print("r,k", (r,k), "candidates",
          sum(comb(k,b) for a in core for b in range(s+1) if 1 <= cod[a]+b <= s),
          "labelled packings", sum(dist.values()), "distinct gamma", len(dist),
          "baseline", base, flush=True)
    return dist

for r in (7, 9, 11):
    D = [run(r, s) for s in (1, 2)]
    d = (r-1)//2
    print("endpoint minima (constant, leading):",
          [(min(g[0] for g in S), min(g[-1] for g in S)) for S in D])
    grid = sorted({-Fraction(a, 2**b) for a in (1, 3, 5, 7) for b in range(18)}
                  | {Fraction(-2), Fraction(-4), Fraction(-8)}, reverse=True)
    # Exact signed objective minima; denominator^d clears denominators.
    def value(g, t):
        a,b = t.as_integer_ratio()
        return sum(c*a**i*b**(d-i) for i,c in enumerate(g))
    allg = D[0].keys() | D[1].keys()
    previous = Fraction(0)
    for i in range(1, d):
        sign = (-1)**i
        runs = []
        started = False
        for x in grid:
            if x >= previous:
                continue
            if all(sign*value(g,x)>0 for g in allg):
                runs.append(x)
                started = True
            elif started:
                break
        if not runs:
            print("NO COMMON GRID SEPARATOR, stage", i, flush=True)
            break
        x = min(runs, key=lambda z: (z.denominator, abs(z.numerator)))
        print("separator", str(x), "sign", sign, "exact scaled minima",
              [min(sign*value(g,x) for g in S) for S in D], flush=True)
        previous = x
```
