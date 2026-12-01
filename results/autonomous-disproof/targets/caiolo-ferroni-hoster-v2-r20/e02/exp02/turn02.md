```python
from collections import Counter
from functools import cache
from itertools import permutations, product
from math import comb
import sympy as sp

def components(mask):
    parent = list(range(6))
    def root(i):
        while parent[i] != i:
            i = parent[i]
        return i
    for e in range(9):
        if mask & (1 << e):
            parent[root(e // 3)] = root(3 + e % 3)
    return len({root(i) for i in range(6)})

cc = [components(s) for s in range(512)]
bridges = [sum(1 << e for e in range(9)
               if s & (1 << e) and cc[s ^ (1 << e)] > cc[s])
           for s in range(512)]

perms = list(permutations(range(3)))
actions = {tuple(3*p[i]+q[j] if not swap else 3*q[j]+p[i]
                 for i in range(3) for j in range(3))
           for p in perms for q in perms for swap in (False, True)}
assert len(actions) == 72

owner, reps, ranks, sizes = {}, [], [], []
for a in sorted(product(range(3), repeat=9), key=sum):
    if a in owner:
        continue
    mask = sum(1 << e for e in range(9) if a[e])
    single = sum(1 << e for e in range(9) if a[e] == 1)
    if bridges[mask] & single:
        continue
    orbit = {tuple(a[e] for e in perm) for perm in actions}
    i = len(reps)
    owner.update((b, i) for b in orbit)
    reps.append(a)
    ranks.append(sum(a) - 6 + cc[mask])
    sizes.append(len(orbit))

# Z[i,j] counts actual labelled flats of type j above a fixed flat of type i.
# Orbit aggregation respects convolution: each intermediate flat of type k
# has the same counts to every upper type. Thus M = Z^{-1} aggregates mu.
Z, M, H = [], [], []
for i, (a, r) in enumerate(zip(reps, ranks)):
    row = Counter()
    doubled = [e for e in range(9) if a[e] == 2]
    for b in product(*(range(n+1) for n in a)):
        j = owner.get(b)
        if j is not None:
            row[j] += 1 << sum(b[e] == 1 for e in doubled)
    assert row[i] == 1 and all(ranks[j] < r for j in row if j != i)
    Z.append(row)

    m = Counter({i: 1})
    for k, count in row.items():
        if k != i:
            for j, v in M[k].items():
                m[j] -= count*v
    M.append({k: v for k, v in m.items() if v})

    # Definition 2.8 gives chi^rev = mu^rev * zeta.
    rev = {j: [0]*(r-ranks[j]+1) for j in row}
    for k, v in M[i].items():
        for j, count in Z[k].items():
            rev[j][r-ranks[k]] += v*count
    assert rev[i] == [1]

    # Sign twist, exact division by x-1, and negative kernel inversion.
    h = [0]*r if r else [1]
    for j, p in rev.items():
        if j == i:
            continue
        d = r-ranks[j]
        assert sum(p) == 0
        prefix = 0
        for ell in range(d):
            prefix += p[ell]
            coeff = (-1)**(d+1)*prefix
            for t, v in enumerate(H[j]):
                h[ell+t] += coeff*v

    # Independently check the proposed rank-gap recurrence, coefficient by coefficient.
    if r:
        check = [0]*r + [(-1)**r]
        for j, count in row.items():
            if j != i:
                d = r-ranks[j]
                for t, v in enumerate(H[j]):
                    term = (-1)**(d+1)*count*v
                    for ell in range(d+1):
                        check[t+ell] += term
        assert check == h+[0], (a, h, check)
    assert h == h[::-1] and h[0] > 0
    H.append(h)

def gamma(h):
    p, g = h.copy(), []
    n = len(p)-1
    for j in range(n//2+1):
        v = p[j]
        g.append(v)
        for k in range(n-2*j+1):
            p[j+k] -= v*comb(n-2*j, k)
    assert not any(p)
    while len(g) > 1 and not g[-1]:
        g.pop()
    return tuple(g)

z = sp.Symbol("z")
def variations(values):
    s = [int(sp.sign(v)) for v in values if v != 0]
    return sum(a*b < 0 for a, b in zip(s, s[1:]))

@cache
def sturm(g):
    P = sp.Poly.from_list(list(reversed(g)), z, domain=sp.QQ)
    S = P.exquo(P.gcd(P.diff()))
    seq = S.sturm() if S.degree() else [S]
    return (int(S.degree()),
            variations([p.LC()*(-1)**p.degree() for p in seq]),
            variations([p.eval(0) for p in seq]),
            variations([p.LC() for p in seq]))

G = [gamma(h) for h in H]
profiles, by_rank, distinct = Counter(), Counter(), {}
failures = []
for i, (a, r, g, n) in enumerate(zip(reps, ranks, G, sizes)):
    sf, vm, v0, vp = sturm(g)
    profiles[(len(g)-1, sf, vm, v0, vp)] += n
    by_rank[r] += n
    distinct.setdefault(r, set()).add(g)
    if vm-v0 != sf or v0 != vp or min(g) < 0:
        failures.append((a, r, H[i], g, (sf, vm, v0, vp), n))

print("All 3^9 vectors classified; bridgeless vectors incl. empty:", len(owner))
print("Host-symmetry orbits checked by both computations:", len(reps))
print("(rank, vector count, distinct G):",
      [(r, by_rank[r], len(distinct[r])) for r in sorted(by_rank)])
print("(deg G, deg S, V(-inf), V(0), V(+inf)) -> vector count:",
      sorted(profiles.items()))
print("Distinct G over all ranks:", len(set(G)))
for a in [(1,)*9, (2,)*9]:
    i = owner[a]
    print("Benchmark A, rank, H ascending, G ascending, Sturm:",
          a, ranks[i], H[i], G[i], sturm(G[i]))
print("Failing vector count:", sum(f[-1] for f in failures))
if failures:
    print("First failure (A, rank, defining-kernel H, G, Sturm, orbit size):",
          failures[0])
```
