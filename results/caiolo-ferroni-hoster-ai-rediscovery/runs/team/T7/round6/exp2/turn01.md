```python
from collections import Counter, defaultdict
from functools import cache
from math import comb
import sympy as sp

N = 1 << 15
E = N - 1
t = sp.Symbol("t")

def bits(s):
    while s:
        b = s & -s
        yield b
        s ^= b

def columns(s):
    return [format(b.bit_length(), "04b") for b in bits(s)]

# Bit v of span[s] records the vector v, including the zero vector.
span = [1] * N
rank = [0] * N
for s in range(1, N):
    b = s & -s
    v = b.bit_length()
    h = span[s ^ b]
    if not (h >> v) & 1:
        h |= sum(1 << (w ^ v) for w in range(16) if (h >> w) & 1)
    span[s] = h
    rank[s] = h.bit_count().bit_length() - 1

core = [s ^ sum(b for b in bits(s) if rank[s ^ b] < rank[s]) for s in range(N)]
nullity = [s.bit_count() - rank[s] for s in range(N)]
assert all(core[core[s]] == core[s] and nullity[core[s]] == nullity[s] for s in range(N))

# Independent constant-term check: signed count of independent primal subsets.
ind = [(-1)**rank[s] if nullity[s] == 0 else 0 for s in range(N)]
for i in range(15):
    b = 1 << i
    for s in range(N):
        if s & b:
            ind[s] += ind[s ^ b]

# A cyclic subset s indexes the dual flat E-s. Proper cyclic submasks
# index its strict upper flats. Group equal summands with their multiplicities.
types = [(0, (1,))]
index = {types[0]: 0}
jid = [-1] * N
jid[0] = 0

@cache
def summand(r, j):
    u, p = types[j]
    k = r - u
    assert k > 0
    a = [0] * (len(p) + k)
    sign = -((-1)**k)
    for i, c in enumerate(p):
        for h in range(k + 1):
            a[i+h] += sign * c
    return tuple(a)

for s in range(1, N):
    if core[s] != s:
        continue
    r = nullity[s]
    counts = Counter({0: 1})
    u = (s - 1) & s
    while u:
        j = jid[u]
        if j >= 0:
            counts[j] += 1
        u = (u - 1) & s
    a = [0] * r + [(-1)**r]
    for j, m in counts.items():
        for h, c in enumerate(summand(r, j)):
            a[h] += m * c
    assert a.pop() == 0 and a == a[::-1] and a[0] == (-1)**rank[s] * ind[s] > 0
    key = (r, tuple(a))
    if key not in index:
        index[key] = len(types)
        types.append(key)
    jid[s] = index[key]

# GL(4,2) orbits for reporting isomorphism counts only; no symmetry
# reduction was used to compute the interval polynomials.
actions = []
for i in range(4):
    for k in range(4):
        if i == k:
            continue
        images = [1 << ((v ^ (((v >> i) & 1) << k)) - 1) for v in range(1, 16)]
        a = [0] * N
        for s in range(1, N):
            b = s & -s
            a[s] = a[s ^ b] | images[b.bit_length()-1]
        actions.append(a)
orbit = [-1] * N
for s in range(N):
    if orbit[s] >= 0:
        continue
    orbit[s] = s
    queue = [s]
    for u in queue:
        for a in actions:
            v = a[u]
            if orbit[v] < 0:
                orbit[v] = s
                queue.append(v)

def variations(signs):
    z = [int(sp.sign(a)) for a in signs if a != 0]
    return sum(a != b for a, b in zip(z, z[1:]))

@cache
def certify(j):
    r, p = types[j]
    n = len(p) - 1
    a = list(p)
    g = []
    for i in range(n//2 + 1):
        c = a[i]
        g.append(c)
        for k in range(n - 2*i + 1):
            a[i+k] -= c * comb(n - 2*i, k)
    assert not any(a) and g[0] > 0 and min(g) >= 0
    P = sp.Poly.from_list(g[::-1], gens=t, domain=sp.QQ)
    Q = P.exquo(P.gcd(P.diff())).monic()
    st = Q.sturm() if Q.degree() else [Q]
    vm = variations([f.LC() * (-1)**f.degree() for f in st])
    v0 = variations([f.eval(0) for f in st])
    return P, Q, vm, v0

spanning = [s for s in range(N) if rank[s] == 4]
byrank = defaultdict(list)
for s in spanning:
    j = jid[core[s]]
    assert j >= 0 and j == jid[core[orbit[s]]] and types[j][0] == s.bit_count()-4
    byrank[types[j][0]].append(s)

planes = [s for s in range(N) if rank[s] == 3 and s.bit_count() == 7]
lines = [s for s in range(N) if rank[s] == 2 and s.bit_count() == 3]
cyclic_planes_with_line = {s for s in range(N) if rank[s] == 3 and core[s] == s
                           and any(s & l == l for l in lines)}
nested = [s for s in spanning if core[s] == s
          and any((s & h) in cyclic_planes_with_line for h in planes)]

print("dual flats, spanning subsets, spanning GL orbits, distinct J:",
      sum(s == core[s] for s in range(N)), len(spanning),
      len({orbit[s] for s in spanning}), len({types[jid[core[s]]][1] for s in spanning}))
print("coloop-free spanning subsets with a line strictly inside a cyclic plane; GL orbits:",
      len(nested), len({orbit[s] for s in nested}))
print("rank | spanning subsets | orbits | distinct J | (deg G,deg Q,V(-inf),V(0)): #distinct J | common cuts q>0")
failures = []
for r, ss in sorted(byrank.items()):
    js = sorted({jid[core[s]] for s in ss})
    stats = Counter()
    polys = []
    for j in js:
        P, Q, vm, v0 = certify(j)
        stats[P.degree(), Q.degree(), vm, v0] += 1
        polys.append(P)
        if vm - v0 != Q.degree():
            s = next(s for s in ss if jid[core[s]] == j)
            failures.append((columns(s), types[j][1], P.as_expr(), Q.as_expr(), vm, v0))
    cuts = []
    d = polys[0].degree()
    if d >= 2 and all(u == v == d and m-z == d for u,v,m,z in stats):
        roots = [[(-b, -a) for (a,b), mult in reversed(P.intervals(eps=sp.Rational(1,10**10)))]
                 for P in polys]
        for k in range(1, d):
            lo = max(row[k-1][1] for row in roots)
            hi = min(row[k][0] for row in roots)
            if lo >= hi:
                cuts.append(None)
                continue
            cut = (lo + hi)/2
            for den in range(1, 10001):
                q = sp.Rational(int(lo*den)+1, den)
                if q < hi:
                    cut = q
                    break
            assert all((-1)**k * P.eval(-cut) > 0 for P in polys)
            cuts.append(cut)
    print(r, len(ss), len({orbit[s] for s in ss}), len(js), dict(stats), cuts)

print("failures:", len(failures), failures[:3])
j = jid[E]
P, Q, vm, v0 = certify(j)
print("S=E columns:", columns(E))
print("J for S=E (ascending coefficients):", types[j][1])
print("G for S=E:", P.as_expr(), "Sturm variations:", vm, v0)
```
