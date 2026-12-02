```python
from collections import Counter, defaultdict
from functools import cache
from itertools import combinations, product
from math import comb

P = 998244353
leaf = ()
arm = (leaf,)

def node(branches):
    return tuple(sorted(branches))

@cache
def hub(a, b):
    return (leaf,) * a + (arm,) * b

def extend(t, d):
    for _ in range(d - 1):
        t = (t,)
    return t

def build(shape, decorations):
    a, b, c = (hub(*h) for h in decorations)
    if shape == (0, 0):  # Three hubs adjacent to a common fourth vertex.
        return node((a, b, c))
    d, e = shape
    return node(b + (extend(a, d), extend(c, e)))

def free_code(t):
    adj = []
    def add(branch, parent):
        v = len(adj)
        adj.append([])
        if parent >= 0:
            adj[parent].append(v)
            adj[v].append(parent)
        for child in branch:
            add(child, v)
    add(t, -1)
    degree = list(map(len, adj))
    fringe = [v for v, d in enumerate(degree) if d <= 1]
    left = len(adj)
    while left > 2:
        left -= len(fringe)
        nxt = []
        for v in fringe:
            for u in adj[v]:
                degree[u] -= 1
                if degree[u] == 1:
                    nxt.append(u)
        fringe = nxt
    def rooted(v, parent):
        return node(rooted(u, v) for u in adj[v] if u != parent)
    return min(rooted(v, -1) for v in fringe)

shapes = list(product(range(1, 4), repeat=2)) + [(0, 0)]
decs = list(product(range(4), repeat=2))
seen_rooted, reps = set(), {}
raw = 0
for shape in shapes:
    base = 4 if shape == (0, 0) else 1 + sum(shape)
    for h in product(decs, repeat=3):
        n = base + sum(a + 2*b for a, b in h)
        if n < 22:
            continue
        raw += 1
        t = build(shape, h)
        if t not in seen_rooted:
            seen_rooted.add(t)
            reps.setdefault(free_code(t), (n, t, (shape, h)))
rows = list(reps.values())
N = max(n for n, _, _ in rows)
print("labelled_total, eligible, eligible_rooted, eligible_free, max_order:",
      len(shapes)*len(decs)**3, raw, len(seen_rooted), len(rows), N)

# Kronecker encoding of the exact integer matching vector. Each coefficient
# is bounded by the total number of edge subsets, at most 2^(N-1).
B = 1 << N
@cache
def matching(t):
    total = free = 1
    for child in t:
        child_total, child_free = matching(child)
        total, free = (total*child_total + B*free*child_free,
                       free*child_total)
    return total, free

def unpack(m):
    a = []
    while m:
        m, x = divmod(m, B)
        a.append(x)
    return tuple(a)

def evaluator(q):
    p = [None] + [pow((1 - pow(q, j, P)) % P, -1, P)
                  for j in range(1, N+1)]
    def close(states):
        v = [0]*4
        for (s, k), x in states.items():
            k += (s >= 3)
            assert k <= 3
            v[k] += x*p[s]
        return tuple(x % P for x in v)
    def opened(t):
        states = {(1, 0): 1}
        for child in t:
            out = defaultdict(int)
            f = factor(child)
            for (s, k), x in states.items():
                for j, l, w in f:
                    out[s+j, k+l] += x*w
            states = {sk: x % P for sk, x in out.items()}
        return states
    @cache
    def factor(t):
        states = opened(t)
        # Keep the parent edge: absorb the open component with a minus sign.
        # Cut it: add no vertices to the parent and close the child component.
        return ([(s, k, -x) for (s, k), x in states.items() if x] +
                [(0, k, x) for k, x in enumerate(close(states)) if x])
    return lambda t: close(opened(t))

ev3, ev243 = evaluator(3), evaluator(243)
by_n, by_m, by_s = defaultdict(list), defaultdict(list), defaultdict(list)
layers, sums = [], []
constant_keys = Counter()
for i, (n, t, recipe) in enumerate(rows):
    v = ev3(t)
    m = matching(t)[0]
    coeff = unpack(m)
    # At q=3, (1-q)^n [y^0]S_T = M_T(1/2).
    inv2 = (P+1)//2
    assert v[0]*pow(-2, n, P) % P == sum(
        x*pow(inv2, k, P) for k, x in enumerate(coeff)) % P
    s = sum(v) % P
    layers.append(v)
    sums.append(s)
    by_n[n].append(i)
    by_m[n, m].append(i)
    by_s[n, s].append(i)
    constant_keys[n, v[0]] += 1

pairs = lambda k: comb(k, 2)
print("free trees by order:", sorted((n,len(ids)) for n,ids in by_n.items()))
print("same-order pairs:", sum(pairs(len(ids)) for ids in by_n.values()))
print("matching classes by multiplicity:", sorted(Counter(map(len, by_m.values())).items()))

masks, twin_orders, samples = Counter(), Counter(), {}
for (n, m), ids in by_m.items():
    for i, j in combinations(ids, 2):
        mask = tuple(k for k in (1, 2, 3) if layers[i][k] != layers[j][k])
        masks[mask] += 1
        twin_orders[n] += 1
        samples.setdefault(mask, (i, j, unpack(m)))
print("genuine matching twin pairs:", sum(masks.values()))
print("matching twin pairs by order:", sorted(twin_orders.items()))
print("twin pairs by set of differing positive layers at 3:", sorted(masks.items()))
print("additional constant-residue ties not matching twins:",
      sum(pairs(k) for k in constant_keys.values()) - sum(masks.values()))
for mask, (i, j, m) in sorted(samples.items()):
    print("sample: differing layers, n, recipes, matching vector, layer vectors, totals:",
          mask, rows[i][0], rows[i][2], rows[j][2], m, layers[i], layers[j],
          sums[i], sums[j])

d3 = 1
for ids in by_n.values():
    for i, j in combinations(ids, 2):
        d = sums[i] - sums[j]
        if d:
            d3 = d3*d % P
print("product of squared nonzero same-order differences at 3:", d3*d3 % P)

ties3 = ties243 = cross3 = cross_both = 0
d243 = 1
for (n, s), ids in by_s.items():
    if len(ids) < 2:
        continue
    second = {i: ev243(rows[i][1]) for i in ids}
    for i, j in combinations(ids, 2):
        ties3 += 1
        cross3 += layers[i] != layers[j]
        a, b = sum(second[i]) % P, sum(second[j]) % P
        d243 = d243*(a-b) % P
        if ties3 <= 5 or a == b:
            print("sum tie at 3: n, recipes, layers at 3, total at 3, totals at 243:",
                  n, rows[i][2], rows[j][2], layers[i], layers[j], s, a, b)
        if a == b:
            ties243 += 1
            cross_both += layers[i] != layers[j] or second[i] != second[j]
            print("SURVIVOR free codes:", free_code(rows[i][1]), free_code(rows[j][1]))
print("sum ties at 3, differing vectors among them, ties remaining at 243, "
      "remaining ties with differing vectors:", ties3, cross3, ties243, cross_both)
print("product of squared 243 differences among 3-ties:", d243*d243 % P)
```
