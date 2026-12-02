```python
from math import isqrt
from collections import Counter
import sympy as S

P = 10**12

def cells(family, p):
    if family == 1:
        c, a, b = p
        sizes = [1, c-1, 1, a-1, b]
        group = [0, 0, 1, 1, 2]
        linked = lambda i, j: {group[i], group[j]} != {1, 2}
        marks = {(0, 2)}
    else:
        k, s, t = p
        cuts = sorted({0, 1, 2, s, t, k})
        ends = cuts[1:]
        h = len(ends)
        sizes = [v-u for u, v in zip(cuts, ends)] + [1, 1]
        def linked(i, j):
            i, j = sorted((i, j))
            if j < h:
                return True
            return i < h and ends[i] <= (s if j == h else t)
        marks = {(0, h), (1, h+1)}
    ids = [i for i, v in enumerate(sizes) if v]
    def quotient(sign):
        def entry(i, j):
            base = (sizes[j] - int(i == j)) if linked(i, j) else 0
            return base + sign * int(tuple(sorted((i, j))) in marks)
        return S.Matrix([[entry(i, j) for j in ids] for i in ids])
    return [sizes[i] for i in ids], quotient(1), quotient(-1)

def roots(Q, twins):
    poly = Q.charpoly().as_poly()
    ans = [(-S.Integer(1), -S.Integer(1))] * twins
    for (lo, hi), mult in poly.intervals(eps=S.Rational(1, P)):
        ans.extend([(lo, hi)] * mult)
    return ans

def compute(family, p):
    z, E, O = cells(family, p)
    N = sum(z)
    d = [int(sum(E.row(i))) for i in range(len(z))]
    weights = Counter()
    for i, zi in enumerate(z):
        for j in range(len(z)):
            if E[i, j]:
                weights[d[i]*d[j]] += zi * int(E[i, j])
    # Oriented counts in the even block count each edge of the full graph once.
    assert sum(weights.values()) == sum(v*w for v, w in zip(z, d))
    rlo = rhi = 0
    for v, w in weights.items():
        h = isqrt(P*P // v)
        rlo += w*h
        rhi += w*(h + int(v*h*h != P*P))
    even = roots(E, N-len(z))
    odd = roots(O, N-len(z))
    merged = even + odd
    llo, lhi = [sorted((r[i] for r in merged), reverse=True)[1] for i in (0, 1)]
    gap = (S.Rational(rlo, P)-1-lhi, S.Rational(rhi, P)-1-llo)
    return gap, weights, O, max(r[0] for r in odd) - sorted((r[1] for r in even), reverse=True)[1]

def bracket(gap, scale=10**8):
    return (int(S.floor(scale*gap[0])), int(S.ceiling(scale*gap[1])), scale)

# Exceptional ranges left by the sufficient conditions 2c+max(a,b)>=8
# and k>=5; count both parity blocks even in these exceptions.
small = {
    1: [(c,a,b) for c in range(1,4) for a in range(1,8-2*c)
        for b in range(1,8-2*c)],
    2: [(k,s,t) for k in range(2,5) for t in range(2,k+1) for s in range(1,t)]
}
for f in (1,2):
    rows = [(p, *compute(f, p)) for p in small[f]]
    worst = min(rows, key=lambda row: row[1][0])
    p, g, w, O, _ = worst
    print("family", f, "exceptions", len(rows), "certified positive",
          sum(row[1][0] > 0 for row in rows),
          "odd strictly beats second even", sum(row[4] > 0 for row in rows))
    print("least-gap tuple", p, "gap bracket (lo,hi,den)", bracket(g),
          "separated from all others", all(q == p or g[1] < v[0] for q,v,*_ in rows))
    print("R = sum count/sqrt(product):", sorted(w.items()),
          "odd quotient polynomial:", O.charpoly().as_expr().factor())

for h in (8, 32, 128, 512):
    for f, p in ((1,(h,1,1)), (2,(h,h-1,h))):
        g, _, _, _ = compute(f, p)
        print("family", f, p, "(half order)*gap bracket",
              bracket(tuple((h+2)*x for x in g), 10**6))
```
