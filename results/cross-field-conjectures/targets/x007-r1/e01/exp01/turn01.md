```python
from fractions import Fraction
from itertools import product, combinations
from collections import Counter

# Each row represents a*x + b*S + c*h + d >= 0 (strict if flagged).
base = [
    (1, 0, 0, 0, True), (0, -1, 0, 0, True),
    (0, 1, 0, 1, False), (-1, -1, 0, 1, True),
    (1, 0, 2, -1, True), (-1, 0, 2, 0, True),
]

def feasible(*extra):
    rows = base + list(extra)
    for _ in range(3):  # Exact Fourier-Motzkin elimination, retaining strictness.
        pos = [r for r in rows if r[0] > 0]
        neg = [r for r in rows if r[0] < 0]
        keep = [r[1:] for r in rows if r[0] == 0]
        for p, n in product(pos, neg):
            keep.append(tuple(-n[0]*a + p[0]*b for a, b in zip(p[1:-1], n[1:-1]))
                        + (p[-1] or n[-1],))
        rows = keep
    return all(c > 0 if strict else c >= 0 for c, strict in rows)

def orbit(start, step):
    seen, path = {}, []
    while start not in seen:
        seen[start] = len(path)
        path.append(start)
        start = step(start)
    return path[seen[start]:]

assert feasible()
assert not feasible((0, 0, -4, 1, False))
assert not feasible((1, 0, -6, 1, False))
print("Exact implications: 4h > 1 and 6h > 1+x. Since (k-1)h <= 1, k <= 4.")

# Canonical full lasso 0,1,...,k-1,entry. C=0, D=1.
for k in (2, 3, 4):
    words = [w for w in product(range(2), repeat=k) if len(set(w)) == 2]
    counts, min_md_c = Counter(), Fraction(1)
    for entry, opp, act in product(range(k), words, words):
        nxt = tuple(range(1, k)) + (entry,)
        merge = next(((i, j) for i, j in combinations(range(k), 2)
                      if act[i] == act[j] and opp[i] != opp[j]), None)
        if merge:
            i, j = merge
            rep = tuple(i if q == j else q for q in range(k))
            trans = {}
            for q in range(k):
                key, dest = (rep[q], opp[q]), rep[nxt[q]]
                assert trans.setdefault(key, dest) == dest
            counts["mergeable"] += 1
            continue
        if act != opp:
            assert all(a != b for a, b in zip(act, opp))
            counts["complement"] += 1
            continue
        counts["match"] += 1
        if len(set(opp[entry:])) < 2:
            continue
        # Against all-D, D-state successors are fixed by the matching lasso.
        # Enumerate every completion of the remaining D-input transitions.
        free = [q for q in range(k) if opp[q] == 0]
        for dests in product(range(k), repeat=len(free)):
            dnext = list(nxt)
            for q, dest in zip(free, dests):
                dnext[q] = dest
            cyc = orbit(0, dnext.__getitem__)
            freq = Fraction(sum(opp[q] == 0 for q in cyc), len(cyc))
            min_md_c = min(min_md_c, freq)
    assert min_md_c == Fraction(1, k)
    # Matched mixed gross <= (k-1)/k; MD gross >= (1+x)/k.
    assert not feasible((-1, 0, -k*(k-1), k-2, False))
    print("full lassos", k, dict(counts), "min C frequency against MD on mixed match:", min_md_c)

# Each simple cycle of an equilibrium recurrent closed walk must attain
# the maximum mean. With matching ruled out for the below-R player,
# every recurrent edge is complementary, hence follows a deterministic map.
survivors = []
for k in (2, 3, 4):
    for n in range(1, k+1):
        for r in range(n+1):
            # One player gets T on r edges, the other on n-r.
            def all_d_floor(j):
                return (j, n-j, -n*(k-1), j, False)
            if feasible(all_d_floor(r), all_d_floor(n-r)):
                survivors.append((k, n, r))
print("Feasible complementary (size, period, number of T edges):", survivors)
assert survivors == [(2, 2, 1), (3, 2, 1)]

# Both machines follow their own complementary map on this alternating
# outcome. Each recurrent state period is even and <=3, hence exactly 2.
# Label its states 0=C,1=D. Enumerate every extension and initial state.
def opponents(k):
    fixed = {(0, 1): 1, (1, 0): 0}
    free = [(q, a) for q in range(k) for a in range(2) if (q, a) not in fixed]
    for suffix in product(range(2), repeat=k-2):
        out = (0, 1) + suffix
        for vals in product(range(k), repeat=len(free)):
            tab = dict(fixed)
            tab.update(zip(free, vals))
            mu = tuple((tab[q, 0], tab[q, 1]) for q in range(k))
            for initial in range(k):
                yield out, mu, initial

def outcomes(me, opp):
    a, f, u = me
    b, g, v = opp
    cyc = orbit((u, v), lambda z: (f[z[0]][b[z[1]]], g[z[1]][a[z[0]]]))
    return tuple((a[i], b[j]) for i, j in cyc)

def two_state(initial, d_on_d):
    return ((0, 1), ((1, 1), (0, d_on_d)), initial)

mc = ((0,), ((0, 0),), 0)
remaining = []
for k in (2, 3):
    reasons = Counter()
    for m in opponents(k):
        out, mu, initial = m
        if k == 3 and initial < 2:
            response = two_state(1-out[initial], 0)
            reason = "two states from cycle start"
        elif out.count(1) == 1:
            z = outcomes(mc, m)
            assert 2*sum(b == 0 for a, b in z) >= len(z)
            # MC earns >= (1+S)/2, requiring x >= 2(k-1)h at NE.
            assert not feasible((1, 0, -2*(k-1), 0, False))
            reasons["one-state C deviation"] += 1
            continue
        elif mu[initial][1] < 2:
            response = two_state(1, 1-out[mu[initial][1]])
            reason = "two states via initial D"
        else:
            assert initial == 2 and out[initial] == 1 and mu[initial][1] == initial
            remaining.append(m)
            reasons["initial D self-loop on D"] += 1
            continue
        z = outcomes(response, m)
        assert k == 3 and len(z) == 2 and set(z) == {(0, 1), (1, 0)}
        reasons[reason] += 1
    print("alternating-cycle opponents", k, dict(reasons))

joint = Counter(outcomes(a, b) for a, b in product(remaining, repeat=2))
assert set(joint) == {((1, 1),)}
print("Remaining ordered pairs by exact eventual outcome:", dict(joint))
```
