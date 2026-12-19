```python
from collections import Counter, defaultdict
from itertools import combinations, permutations, product
import numpy as np

# Labels: C5=0..4, six rectangle rows A=5..10, K3=11..13,
# four rectangle columns Q=14..17, last row r=18, D=19..23.
C, A, T, Q, D = [list(range(*s)) for s in
                  [(0, 5), (5, 11), (11, 14), (14, 18), (19, 24)]]
r = 18
FULL = (1 << 24) - 1
def mask(vertices):
    return sum(1 << v for v in vertices)

# g is the G-edge mask on D in lexicographic pair order.
# h is the H-neighbor mask of r on D. Simultaneously relabel D.
pairs = list(combinations(range(5), 2))
def bitmap(images):
    tab = [0] * (1 << len(images))
    for m in range(1, len(tab)):
        b = m & -m
        tab[m] = tab[m ^ b] | (1 << images[b.bit_length() - 1])
    return tab

actions = [(bitmap([pairs.index(tuple(sorted((s[i], s[j])))) for i, j in pairs]),
            bitmap(s)) for s in permutations(range(5))]
seen, params, weights = set(), [], []
for g, h in product(range(1024), range(31)):
    if (g, h) not in seen:
        orbit = {(pg[g], ph[h]) for pg, ph in actions}
        seen.update(orbit)
        params.append((g, h))
        weights.append(len(orbit))
assert len(seen) == sum(weights) == 31744
weights = np.array(weights)
gs, hs = np.array(params).T
L = len(params)

adj = [0] * 24
variable = {}
def edge(i, j):
    adj[i] |= 1 << j
    adj[j] |= 1 << i

for i in C:
    edge(i, (i + 1) % 5)
for part in (A + [r], T, Q + D):
    for i, j in combinations(part, 2):
        edge(i, j)
for i, j in product(C + A + [r], T + Q + D):
    if not (i in A and j in Q):
        edge(i, j)
for b, (i, j) in enumerate(pairs):
    variable[D[i], D[j]] = ((gs >> b) & 1).astype(bool)
for i in range(5):
    variable[r, D[i]] = ((hs >> i) & 1) == 0

def degree(v):
    d = np.full(L, adj[v].bit_count())
    for e, present in variable.items():
        if v in e:
            d -= ~present
    return d
assert np.all(np.min([degree(v) for v in range(24)], axis=0) == 14)

# Canonical vertex subsets: use dihedral symmetry on C and prefix
# representatives on each of the three interchangeable clique classes.
dih = [bitmap([(k + sign*i) % 5 for i in C])
       for k, sign in product(C, (1, -1))]
cc = [min(p[m] for p in dih) for m in range(32)]
def prefixes(part):
    return [mask(part[:i]) for i in range(len(part) + 1)]
pa, pt, pq = map(prefixes, (A, T, Q))
ma, mt, mq = pa[-1], pt[-1], pq[-1]
mw = FULL ^ ((1 << 18) - 1)
def norm(m):
    return (cc[m & 31] | pa[(m & ma).bit_count()] | pt[(m & mt).bit_count()]
            | pq[(m & mq).bit_count()] | (m & mw))

states = []
literal_halves = []
for c, a, t, q, w in product(range(32), pa, pt, pq, range(64)):
    m = c | a | t | q | (w << 18)
    n = m.bit_count()
    if c == cc[c] and n <= 12 and n % 2 == 0:
        states.append(m)
    if n == 12:
        literal_halves.append(m)
states.sort(key=int.bit_count)
idx = {m: i for i, m in enumerate(states)}

# Exact perfect-matching counts for every parameter orbit in parallel.
# Each count is <= 11!! = 10395. Accumulate identical twin subproblems
# with their multiplicities, not just once.
p = np.zeros((len(states), L), dtype=np.int16)
p[0] = 1
for i, m in enumerate(states[1:], 1):
    x = m & -m
    u = x.bit_length() - 1
    rest = m ^ x
    nbr = rest & adj[u]
    fixed = Counter()
    while nbr:
        y = nbr & -nbr
        nbr ^= y
        j = idx[norm(rest ^ y)]
        present = variable.get((u, y.bit_length() - 1))
        if present is None:
            fixed[j] += 1
        else:
            p[i] += p[j] * present
    for j, mult in fixed.items():
        p[i] += mult * p[j]

f9 = mask(Q + D)
fc = np.all([p[idx[norm(f9 ^ (1 << u))]] > 0 for u in Q + D], axis=0)
assert np.array_equal(fc, gs != 0)
half = np.array([i for i, m in enumerate(states) if m.bit_count() == 12])
opp = np.full(len(states), -1)
opp[half] = [idx[norm(FULL ^ states[i])] for i in half]
closed = np.all((p[half] > 0) == (p[opp[half]] > 0), axis=0)
def tally(flag):
    return int(flag.sum()), int(weights[flag].sum())
print("Counts (D-relabeling orbits, labeled parameters):")
print("raw", tally(np.ones(L, bool)), "factor-critical", tally(fc),
      "raw closed", tally(closed), "factor-critical and closed", tally(fc & closed))
for hsize in range(5):
    f = fc & np.array([int(h).bit_count() == hsize for h in hs])
    print("r missing", hsize, "eligible", tally(f), "closed", tally(f & closed))

good = np.flatnonzero(fc & closed)
if len(good):
    counts = np.ascontiguousarray(p[:, good])
    def vertex_class(v):
        return 0 if v < 5 else 1 if v < 11 else 2 if v < 14 else 3 if v < 18 else v
    groups = defaultdict(list)
    for u, v in combinations(range(24), 2):
        if adj[u] & (1 << v):
            groups[vertex_class(u), vertex_class(v)].append((u, v))
    literal = [(m, idx[norm(m)]) for m in literal_halves]
    missing = np.zeros(len(good), dtype=int)
    witnesses = {}
    for edges in groups.values():
        u, v = e = edges[0]
        em = (1 << u) | (1 << v)
        records = {}
        for m, i in literal:
            if m & em == em:
                records.setdefault((i, idx[norm(m ^ em)]), m)
        s, rem = np.array(list(records)).T
        masks = np.array(list(records.values()))
        present = variable[e][good] if e in variable else np.ones(len(good), bool)
        ok = ((counts[s] == counts[rem]) & (counts[s] > 0)
              & (counts[opp[s]] > 0) & present)
        found = ok.any(axis=0)
        # One actual 24-bit witness mask for the representative of each
        # witnessed edge orbit; transport it by symmetry to the other edges.
        witnesses[e] = np.where(found, masks[ok.argmax(axis=0)], 0)
        missing += len(edges) * (present & ~found)

    hist = Counter()
    for j, n in enumerate(missing):
        hist[int(n)] += int(weights[good[j]])
    best = int(missing.min())
    j = int(missing.argmin())
    b = good[j]
    print("Minimum edges without witnesses:", best,
          "labeled minimizers:", hist[best], "labeled counterexamples:", hist[0])
    print("Minimizer (g,h):", params[b], "edges:",
          sum(int(degree(v)[b]) for v in range(24)) // 2)
    print("Minimizer edge-orbit representatives (u,v,multiplicity,witness_hex); '-' = no witness:")
    for edges in groups.values():
        e = edges[0]
        if e not in variable or variable[e][b]:
            w = witnesses[e][j]
            print(*e, len(edges), format(w, "06x") if w else "-")
else:
    print("No eligible closure-passing case; the minimum over survivors is undefined.")
```
