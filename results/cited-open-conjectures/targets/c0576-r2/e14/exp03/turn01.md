```python
from itertools import combinations, combinations_with_replacement, permutations
from collections import Counter
from functools import lru_cache
from math import comb, factorial, prod

# Primal points: nonzero even-weight six-bit words. A dual word uses bits 0,...,4.
pts = [p for p in range(1, 64) if p.bit_count() % 2 == 0]
lines = sorted({tuple(sorted((p, q, p ^ q))) for p, q in combinations(pts, 2)})
idx = {L: i for i, L in enumerate(lines)}
assert len(pts) == 31 and len(lines) == 155

def ann(L):
    return sum(1 << u for u in range(32) if all((u & p).bit_count() % 2 == 0 for p in L))

la = list(map(ann, lines))
u = [1, 2, 4, 8, 16, 31]
# h_F = alpha - sum_{proper G containing F} x_G.
# 2B = 12 h_E - 6 sum_i h_{H_i} + 2 sum_{i<j} h_{H_i cap H_j}.
base = [(1, 12)] + [(1 | (1 << v), -6) for v in u]
base += [(1 | (1 << v) | (1 << w) | (1 << (v ^ w)), 2) for v, w in combinations(u, 2)]

# Each entry records (annihilator of a subjoin, size of the chosen subtuple).
# Rank(join) >= size+1 is exactly the indicated cardinality test.
def extend(subs, a):
    new = []
    for mask, k in subs:
        m = mask & a
        if m.bit_count() > (1 << (3-k)):
            return None
        new.append((m, k+1))
    return subs + tuple(new)

empty = ((2**32-1, 0),)

def binom(n, k):
    return prod(n-i for i in range(k)) // factorial(k)

terms = [[] for _ in range(5)]
for k in range(5):
    for inds in combinations_with_replacement(range(len(base)), k):
        subs = empty
        for j in inds:
            subs = extend(subs, base[j][0])
            if subs is None:
                break
        if subs is None:
            continue
        mult = Counter(inds)
        v = factorial(k) * prod(base[j][1]**n for j, n in mult.items()) // prod(factorial(n) for n in mult.values())
        q = (-1)**k * prod(binom(base[j][1], n) for j, n in mult.items())
        terms[k].append((subs, v, q))

def mixed(extra):
    d = 4-len(extra)
    vol = chi = 0
    for k in range(d+1):
        for subs, v, q in terms[k]:
            for a in extra:
                subs = extend(subs, a)
                if subs is None:
                    break
            if subs is not None:
                chi += q
                if k == d:
                    vol += v
    return vol, chi

# The K-theory calculation expands prod_F (1-eta_F)^c_F,
# eta_F=1-[L_{h_F}^{-1}]. The Euler value of an eta monomial is
# the dragon-Hall indicator, including 1 for the empty monomial.
v0, q0 = mixed(())
print("origin V,Q:", v0, q0)
assert (v0, q0) == (0, -1)

actions = []
for perm in permutations(range(6)):
    image = {p: sum(1 << perm[i] for i in range(6) if p & (1 << i)) for p in pts}
    actions.append(tuple(idx[tuple(sorted(image[p] for p in L))] for L in lines))
canon = [min(g[i] for g in actions) for i in range(155)]

@lru_cache(None)
def axis(c):
    v, q = mixed((la[c],))
    return 4*v, -q

print("single-line representative, count, V slope, Q slope:")
for c, n in sorted(Counter(canon).items()):
    print(lines[c], n, *axis(c))

unseen = set(combinations(range(155), 2))
profiles = Counter()
orbcounts = Counter()
bad = []
while unseen:
    i, j = min(unseen)
    orb = {tuple(sorted((g[i], g[j]))) for g in actions}
    assert orb <= unseen
    unseen.difference_update(orb)
    vi, qi = axis(canon[i])
    vj, qj = axis(canon[j])
    v, e = mixed((la[i], la[j]))
    m = 12*v
    axes = tuple(sorted(((vi, qi), (vj, qj))))
    key = (axes, m, e)
    profiles[key] += len(orb)
    orbcounts[key] += 1
    assert min(vi, vj, m) >= 0
    def test(s, t):
        V = v0 + vi*s + vj*t + m*s*t
        Q = q0 + qi*s + qj*t + e*s*t
        if V > 0 and Q < 0:
            bad.append((lines[i], lines[j], s, t, V, Q))
    for s, t in ((1, 0), (0, 1), (1, 1)):
        test(s, t)
    A, C, D = q0+qi+qj+e, qi+e, qj+e
    if vi+vj+m > 0 and A >= 0:
        if C < 0:
            test(2+A//(-C), 1)
        if D < 0:
            test(1, 2+A//(-D))
        if e < 0:
            n = 1
            while A+(C+D)*n+e*n*n >= 0:
                n *= 2
            test(1+n, 1+n)

print("pair orbits:", sum(orbcounts.values()), "labelled pairs:", sum(profiles.values()))
print("((V_s,Q_s),(V_t,Q_t)), V_st, Q_st : orbits, labelled pairs")
for key in sorted(profiles):
    print(key, ":", orbcounts[key], profiles[key])
print("big negative representatives:", bad)
```
