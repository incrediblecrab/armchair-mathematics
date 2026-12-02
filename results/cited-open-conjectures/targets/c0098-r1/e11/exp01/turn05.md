```python
from collections import Counter
from itertools import combinations, product

p = 41
A = {0, 1, 40}
inv = [0] + [pow(x, -1, p) for x in range(1, p)]
stab = [(s, u) for s in range(1, p) for u in range(p)
        if {(s*x + u) % p for x in A} == A]

# Fix the first off-axis point to (0,1) without moving the axis.
# Keep every possible second point, not just a capacity witness.
B = {-x % p for x in A}
seconds = []
for a in range(1, p):
    for x in range(p):
        if (x, a) == (0, 1):
            continue
        if not {(x-z)*inv[a] % p for z in A} <= B:
            continue
        if a != 1 and x*inv[(a-1) % p] % p not in B:
            continue
        seconds.append((x, a))
assert seconds == [(0, 40)] and stab == [(1, 0), (40, 0)]
print("axis", sorted(A), "all affine stabilizers", stab,
      "all second points at d=3", seconds, flush=True)

# Put the largest section on quotient ray (1,0). A doubled d=3 section
# projects to ±s(b,1), s != 0. For EACH large-section height h, the two
# mixed quotient rays have finite coordinates b-h/s and b+h/s.
# These are exactly the support rays of the mixed charge: the fibers are
# nonempty, regardless of axial shears, stabilizers, or fiber contents.
def finite_ray(v):
    x, y = v
    return x*inv[y % p] % p if y % p else None

for b, s in product(range(p), range(1, p)):
    for h in range(1, p):
        got = {finite_ray((h-e*s*b, -e*s)) for e in (-1, 1)}
        assert got == {(b-h*inv[s]) % p, (b+h*inv[s]) % p}

budgets = [(3,)*8+(14,), (3,)*8+(15,),
           (3,)*7+(4,14), (3,)*7+(5,14)]
records = []
for D in budgets:
    E = 40-sum(D)
    small = D[:-1]
    d = D[-1]
    caps = {3:2, 4:2, 5:4}
    nlo = 38-sum(caps[v] for v in small)
    nhi = 40-3-d
    # Even granting every exceptional section its full capacity, how many
    # d=3 sections must have BOTH off-axis points?
    g = 38-nhi-sum(caps[v] if v != 3 else 1 for v in small)
    m = (nlo+2)//3
    # T contains b and the reflection pairs b±h/s; each pair accounts for
    # at most two of the m distinct nonzero heights.
    pairs = (m+1)//2
    qmax = len(small)+E
    assert g > 0
    records.append((D, E, nlo, nhi, m, g, pairs, qmax))
    print("D", D, "E", E, "large n", (nlo,nhi), "min heights", m,
          "required distinct centers", g, "min opposite pairs/center", pairs,
          "max finite quotient directions", qmax, flush=True)

# Exhaust all T with even ONE qualifying center. Translate it to zero
# and dilate one of its opposite pairs to ±1. The finite quotient
# coordinates admit these affine changes while fixing the large ray.
def center_counts(q, pairs):
    Bsize = 1+2*pairs
    if Bsize > q:
        return Counter(), None
    hist = Counter()
    best = None
    for extra_pairs in combinations(range(2,21), pairs-1):
        radius = (1,)+extra_pairs
        base = {0} | {e*x % p for e in (-1,1) for x in radius}
        for extra in combinations(sorted(set(range(p))-base), q-Bsize):
            T = base.union(extra)
            centers = tuple(sorted(b for b in T
                             if sum((2*b-t) % p in T for t in T) >= Bsize))
            hist[len(centers)] += 1
            if best is None or len(centers)>len(best[1]):
                best = (tuple(sorted(T)), centers)
    return hist, best

data = {}
for pairs,q in sorted({(pairs,q) for D,E,nlo,nhi,m,g,pairs,qmax in records
                       for q in range(len(D)-1,qmax+1)}):
    hist,best = center_counts(q,pairs)
    data[pairs,q] = max(hist,default=0)
    print("q",q,"pairs",pairs,"normalized sets by number of qualifying centers",
          sorted(hist.items()),"maximizer",best,flush=True)

for D,E,nlo,nhi,m,g,pairs,qmax in records:
    mx = max(data[pairs,q] for q in range(len(D)-1,qmax+1))
    print("mixed support screen", D, "max centers", mx, "< required", g,
          "survives",mx>=g,flush=True)
    assert mx < g
```
