```python
from itertools import combinations, combinations_with_replacement
from collections import defaultdict
from fractions import Fraction
from math import prod

V = range(7)
edges = list(combinations(V, 2))
D = [e for e in edges if e[1] - e[0] not in (1, 6)]

def crosses(e, f):
    a, b = e
    c, d = f
    return a < c < b < d or c < a < d < b

tri = [T for T in combinations(D, 4)
       if not any(crosses(e, f) for e, f in combinations(T, 2))]

def orbit(T):
    return {tuple(sorted(tuple(sorted(((s*a+k) % 7, (s*b+k) % 7)))
                         for a, b in T))
            for s in (-1, 1) for k in V}

reps = sorted({min(orbit(T)) for T in tri})
assert len(tri) == 42 and len(reps) == 4 and sum(len(orbit(T)) for T in reps) == 42
mons = {m for T in tri for d in range(7) for m in combinations_with_replacement(T, d)}
print("Triangulations, representatives, distinct monomials including 1:",
      len(tri), len(reps), len(mons), flush=True)

one = {(0, 0, 0, 0): 1}

def mul(P, Q):
    out = defaultdict(int)
    for (a, b, c, d), u in P.items():
        for (i, j, k, l), v in Q.items():
            out[a+i, b+j, c+k, d+l] += u*v
    return dict(out)

def add(P, Q):
    out = P.copy()
    for k, v in Q.items():
        out[k] = out.get(k, 0) + v
    return out

def chart(T):
    P = {e: one for e in edges if e not in D}
    for j, e in enumerate(T):
        P[e] = {tuple(int(i == j) for i in range(4)): 1}
    def arc(a, b):
        e = tuple(sorted((a, b)))
        if e not in P:
            j, (u, v) = next((j, f) for j, f in enumerate(T) if crosses(e, f))
            N = add(mul(arc(a, u), arc(b, v)), mul(arc(a, v), arc(b, u)))
            P[e] = {k[:j] + (k[j]-1,) + k[j+1:]: c for k, c in N.items()}
        return P[e]
    for e in D:
        arc(*e)
    for a, b, c, d in combinations(V, 4):
        assert mul(P[a,c], P[b,d]) == add(mul(P[a,b], P[c,d]), mul(P[a,d], P[b,c]))
    return P

best = [(0, 1) for _ in range(7)]
near = None
hits = {}
totals = [0]*8
labels = ("products", "nonempty_slices", "nonsingleton_slices", "positive_flank_triples",
          "positive_flank_triples_centered_at_q=0", "gapped_slices",
          "failed_LC_inequalities", "nonunimodal_slices")
print("Counts in order:", labels)

def search(T):
    global near
    P = chart(T)
    nonfan = not set.intersection(*(set(e) for e in T))
    children = defaultdict(list)
    reduced = sorted(m for m in mons if not any(e in T for e in m))
    for m in reduced:
        if m:
            children[m[:-1]].append(m[-1])
    stats = [0]*8
    def visit(m, F):
        global near
        stats[0] += 1
        d = len(m)
        mixed = len(set(m)) >= 2
        for j in range(4):
            rows = defaultdict(dict)
            for k, c in F.items():
                rows[k[:j]+k[j+1:]][k[j]] = c
            stats[1] += len(rows)
            for beta, row in rows.items():
                if len(row) == 1:
                    continue
                stats[2] += 1
                lo, hi = min(row), max(row)
                gap = len(row) != hi-lo+1
                if gap:
                    stats[5] += 1
                bad = False
                for q in range(lo+1, hi):
                    L, C, R = (row.get(i, 0) for i in (q-1, q, q+1))
                    lr, cc = L*R, C*C
                    if not lr:
                        continue
                    stats[3] += 1
                    stats[4] += (q == 0)
                    if cc < lr:
                        stats[6] += 1
                        bad = True
                    if cc and lr*best[d][1] > cc*best[d][0]:
                        best[d] = (lr, cc)
                    if q == 0 and mixed and nonfan and cc and (
                            near is None or lr*near[1] > cc*near[0]):
                        near = (lr, cc, (T, m, j, beta, lo, tuple(row.get(i, 0)
                                                                for i in range(lo, hi+1))))
                if gap or bad:
                    vals = tuple(row.get(i, 0) for i in range(lo, hi+1))
                    witness = (T, m, j, beta, lo, vals)
                    if gap:
                        hits.setdefault("gap", witness)
                    if bad:
                        hits.setdefault("LC", witness)
                    peak = vals.index(max(vals))
                    if (any(vals[i] > vals[i+1] for i in range(peak)) or
                        any(vals[i] < vals[i+1] for i in range(peak, len(vals)-1))):
                        stats[7] += 1
                        hits.setdefault("unimodality", witness)
                # All other rows are unimodal by interval support and log-concavity.
        for e in children[m]:
            visit(m+(e,), mul(F, P[e]))
    visit((), one)
    assert stats[0] == len(reduced)
    return stats

for T in reps:
    s = search(T)
    print("seed", T, "orbit", len(orbit(T)), "counts", s, flush=True)
    totals = [a+b for a, b in zip(totals, s)]
print("Totals:", totals)
print("Maximum LR/C² with L,C,R positive by exact degree:",
      {d: str(Fraction(*r)) for d, r in enumerate(best) if r[0]})
print("Failures:", hits)

def verify_by_flip(w):
    import sympy as sp
    T, m, j, beta, lo, vals = w
    y = T[j]
    z, = [e for e in D if crosses(y, e) and
          not any(crosses(e, f) for f in T if f != y)]
    U = T[:j] + (z,) + T[j+1:]
    P = chart(U)
    F = one
    for e in m:
        F = mul(F, P[e])
    x = sp.symbols("u0:3")
    def layer(F, k):
        return sum(c*prod(t**v for t, v in zip(x, a[:j]+a[j+1:]))
                   for a, c in F.items() if a[j] == k)
    E = layer(P[y], -1)
    assert all(a[j] == -1 for a in P[y])
    target = prod(t**v for t, v in zip(x, beta))
    got = []
    for q in range(lo, lo+len(vals)):
        transported = sp.cancel(layer(F, -q)*E**(-q)).expand()
        got.append(transported.as_coefficients_dict().get(target, 0))
    assert tuple(got) == vals
    print("Layer verification: seed, factors, varying diagonal, fixed exponents, first q, row:",
          T, m, y, beta, lo, vals)
    print("Neighbor, exchange polynomial (u's in fixed-coordinate order), recovered row:",
          U, E, got)

if hits:
    for w in dict.fromkeys(hits.values()):
        verify_by_flip(w)
elif near:
    print("Strongest mixed nonfan triple centered at zero, LR/C²:", Fraction(near[0], near[1]))
    verify_by_flip(near[2])
```
