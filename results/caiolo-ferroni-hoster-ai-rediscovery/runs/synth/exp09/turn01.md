```python
from itertools import product, permutations
from functools import lru_cache
from math import comb, factorial
from time import monotonic

# The endpoint edge lists are absent from the log. Start with the explicit
# complete-graph case, where both pencil lines are spanned by old edges.
P = [p for p in product(range(4), repeat=4)
     if p[0] == 0 and all(p[i] <= 1 + max(p[:i]) for i in range(1, 4))]
s = {p: max(p) + 1 for p in P}
up = {p: [q for q in P if all(p[i] != p[j] or q[i] == q[j]
                                for i in range(4) for j in range(i))]
      for p in P}
axes = [(0, 1), (2, 3), (0, 2)]

def forest(p, seq):
    labels = list(p)
    for i in seq:
        a, b = (labels[j] for j in axes[i])
        if a == b:
            return False
        labels = [a if t == b else t for t in labels]
    return True

@lru_cache(None)
def ways(z, h, k):
    if k < 0 or k > h:
        return 0
    if not h:
        return 1
    return (z + k)*ways(z, h-1, k) + ways(z, h-1, k-1)

def chow(n, A, B):
    supp = [(0, 1)]*A + [(1, 2)]*B
    masks = range(1 << len(supp))
    delta = {}
    for p in P:
        for f in masks:
            points = [i for i in range(len(supp)) if f >> i & 1]
            # Independent indeterminates for each point: a nonzero minor
            # exists exactly when some assignment has a projected forest.
            delta[p, f] = max((len(t) for l in range(1, min(3, len(points))+1)
                              for t in permutations(range(3), l) if forest(p, t)
                              and any(all(axis in supp[i] for axis, i in zip(t, cols))
                                      for cols in permutations(points, l))), default=0)

    types = [(p, f) for p in P for f in masks
             if all(delta[p, f | (1 << i)] > delta[p, f]
                    for i in range(len(supp)) if not (f >> i & 1))
             and all(1 + delta[q, f] > delta[p, f] for q in up[p]
                     if s[q] == s[p]-1)]
    offset = {t: s[t[0]]-1-delta[t] for t in types}
    successors = {(p, f): [(q, g) for q, g in types if q in up[p] and f & g == f]
                  for p, f in types}
    H = n-4
    states = sorted((h+offset[t], h, t) for t in types for h in range(H+1))
    # Kronecker evaluation. Thm 4.9 bounds H*(1) by 2^r times the
    # number of maximal chains, itself at most |E|^r.
    r = n-1
    W = 2+r*(1+(comb(n, 2)+len(supp)).bit_length())
    X = 1 << W
    U = {t: [None]*(H+1) for t in types}
    for d, h, t in states:
        v = [0]*d
        for w in successors[t]:
            off = offset[w]
            for k in range(min(h, d-off-1)+1):
                v[k+off] += ways(s[w[0]], h, k)*U[w][k]
        # U=(-1)^corank H*(X); solve (F*)^{-1} H* = zeta^{rev,sgn}
        # using Props. 4.6-4.7. The h free old blocks are labelled.
        z = sum((a << (W*(d-j+1)))-a for j, a in enumerate(v) if a)
        U[t][h] = (1 << (W*d)) - z//(X-1)
    val = (-1)**r * U[((0, 1, 2, 3), 0)][H]
    c = [(val >> (W*i)) & (X-1) for i in range(r)]
    assert val >> (W*r) == 0 and c == c[::-1] and min(c) > 0
    return c

def gamma(c):
    d = len(c)-1
    g = []
    for i in range(d//2+1):
        g.append(c[i]-sum(a*comb(d-2*j, i-j) for j, a in enumerate(g)))
    return g

def combine(gs, weights):
    return [sum(a*b for a, b in zip(col, weights)) for col in zip(*gs)]

def signat(g, p, q):
    a, b = g[-1], 1
    for v in reversed(g[:-1]):
        b *= q
        a = -p*a + b*v
    return (a > 0)-(a < 0)

def separators(gs, subdivisions=24):
    out = [(0, 1)]
    last = 1
    assert all(g[0] > 0 for g in gs)
    for e in range(-130, 21):
        for i in range(subdivisions):
            p = (subdivisions+i) << max(0, e)
            q = subdivisions << max(0, -e)
            if all(signat(g, p, q) == -last for g in gs):
                out.append((p, q))
                last = -last
    return out

assert chow(4, 0, 0) == [6, 18, 6]
for n in (7, 75):
    start = monotonic()
    seeds = [gamma(chow(n, a, b)) for a, b in ((0,0), (1,0), (0,1), (1,1))]
    components = [combine(seeds, w) for w in
                  ((1,0,0,0), (-1,1,0,0), (-1,0,1,0), (1,-1,-1,1))]
    assert components[0][0] == factorial(n-1)
    if n == 7:
        assert gamma(chow(n, 2, 3)) == combine(components, (1, 2, 3, 6))
        print("K7 gamma components (constant, A, B, AB):", components)
    print("n", n, "gamma constants:", [g[0] for g in components],
          "seconds:", round(monotonic()-start, 2), flush=True)
    sep = separators(components)
    print("common negative gamma root brackets:", len(sep)-1,
          "of", len(components[0])-1, flush=True)
    if len(sep) == len(components[0]):
        from fractions import Fraction
        print("exact separating arguments -t, t =",
              [str(Fraction(p, q)) for p, q in sep])
    else:
        for a,b in ((0,0), (1,1), (10,1), (1,10), (100,100), (10**6,10**6)):
            g = combine(components, (1,a,b,a*b))
            print((a,b), "individual sign changes:", len(separators([g]))-1)
```
