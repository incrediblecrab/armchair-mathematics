```python
from functools import cache
from itertools import combinations, product
from math import comb
import sympy as sp

r = sp.symbols("r")
B, A, C, D, E = range(5)

def arc(u, v):
    g, i = u
    h, j = v
    base = (h - g) % 5 in (1, 2)
    flip = ({g, h} == {A, D} and i == j) or (
        B in (g, h) and (A in (g, h) or D in (g, h))
        and (i if g == B else j) == 1
    )
    return base != flip

# Slots 2g, 2g+1 are the first and second occurrences of class g.
# Root at B; requiring first occurrences before second ones counts each
# rooted class word once, even when its two slots represent one vertex.
def count_words(vertices):
    out = [sum(1 << j for j, v in enumerate(vertices) if arc(u, v))
           for u in vertices]

    @cache
    def dp(mask, last):
        if mask == 1023:
            return out[last] & 1
        choices = out[last] & ~mask
        total = 0
        while choices:
            bit = choices & -choices
            choices -= bit
            j = bit.bit_length() - 1
            if j % 2 == 0 or mask & (bit >> 1):
                total += dp(mask | bit, j)
        return total

    fixed = (0, 4, 6, 8, 2, 1, 5, 7, 9, 3)  # (B,C,D,E,A)^2
    fixed_ok = all(out[i] & (1 << j) for i, j in zip(fixed, fixed[1:] + fixed[:1]))
    return dp(1, 0), fixed_ok

def partitions(p=()):
    if len(p) == 4:
        yield p
    else:
        for i in range(1, max(p, default=0) + 2):
            yield from partitions(p + (i,))

H = [0] * 6
for a, aa, d, dd in partitions():
    # Only the A,D matching compares indices across classes.
    ad_weight = sp.prod(r-i for i in range(max(a, aa, d, dd)))
    for b, bb, b_weight in [(1, 1, 1), (1, 2, r-1), (2, 1, r-1),
                             (2, 2, r-1), (2, 3, (r-1)*(r-2))]:
        indices = (b, bb, a, aa, 1, 1, d, dd, 1, 1)
        n, fixed_ok = count_words([(j//2, i) for j, i in enumerate(indices)])
        assert fixed_ok == (b == bb == 1)
        h = (a == aa) + (d == dd) + (b == bb)
        for t in range(3):  # t of C,E use the same vertex twice
            ce_weight = comb(2, t) * r**2 * (r-1)**(2-t)
            # Two of ten root positions are in B, hence the factor 5.
            H[h+t] += 5*n*ad_weight*b_weight*ce_weight

H = [sp.expand(x) for x in H]
W = [sp.expand(sum(comb(h, j)*H[h] for h in range(j, 6))) for j in range(6)]
C2 = sp.factor(sum((-1)**j*w for j, w in enumerate(W))/10)
assert sp.expand(10*C2 - H[0]) == 0

def concrete(s):
    V = [(g, i) for g in range(5) for i in range(1, s+1)]
    arcs = {(u,v) for u in V for v in V if (v[0]-u[0]) % 5 in (1,2)}
    for i in range(1, s+1):
        tri = [(A,i), (D,i), (B,1)]
        for u,v in zip(tri, tri[1:] + tri[:1]):
            arcs.remove((u,v))
            arcs.add((v,u))
    assert arcs == {(u,v) for u in V for v in V if arc(u,v)}
    assert all(sum((u,v) in arcs for v in V) == 2*s ==
               sum((v,u) in arcs for v in V) for u in V)
    return V, arcs

# Independent direct enumeration on the smallest admissible graph.
V, arcs = concrete(2)
out = {u: [v for v in V if (u,v) in arcs] for u in V}
direct = [0]*6
witness = None
def visit(path, counts):
    global witness
    if len(path) == 10:
        if (path[-1], path[0]) in arcs:
            h = 10-len(set(path))
            direct[h] += 1
            if h == 0 and witness is None:
                witness = path
        return
    for v in out[path[-1]]:
        g = v[0]
        if counts[g] < 2:
            counts[g] += 1
            visit(path+(v,), counts)
            counts[g] -= 1

for u in V:
    visit((u,), [int(g == u[0]) for g in range(5)])
assert direct == [x.subs(r,2) for x in H]
print("r=2 direct rooted H:", direct, "simple cycle:", witness)

for s in (2,3,4,5):
    V, arcs = concrete(s)
    groups = [[v for v in V if v[0] == g] for g in (B,C,D,E)]
    paths = [p for p in product(*groups) if all(e in arcs for e in zip(p,p[1:]))]
    closures = {sum(all((u,p[0]) in arcs and (p[-1],u) in arcs for u in pair)
                    for p in paths)
                for pair in combinations([v for v in V if v[0] == A],2)}
    assert closures == {s**3}
    print("r =", s, "common fixed-order tuples per anchor pair =", s**3,
          "fixed-order simple cycles = 0", "W =", tuple(w.subs(r,s) for w in W),
          "C2 =", C2.subs(r,s))

for j, w in enumerate(W):
    print(f"W_{j} =", sp.factor(w))
print("C2 =", C2)
print("W degrees and leading coefficients:", [(sp.degree(w,r), sp.LC(sp.Poly(w,r))) for w in W])
```
