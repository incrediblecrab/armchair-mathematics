```python
from collections import Counter, defaultdict
from functools import cache
from hashlib import sha256
from itertools import chain, combinations, product
from math import comb, prod

rowspec = [
    [(1,3)], [(2,2),(5,1)], [(2,2),(3,1)], [(3,3)],
    [(4,3)], [(1,1),(4,1),(5,1)], [(5,2),(6,1)], [(6,3)]
]
rows, cols, fixed = [], [[] for _ in range(6)], []
n = 0
for row in rowspec:
    cells = []
    for c, w in row:
        cell = tuple(range(n, n+w))
        n += w
        cells.append(cell)
        cols[c-1].append(cell)
        fixed.extend(zip(cell, cell[1:]))
    rows.append(cells)
assert n == 24

def wirings(cells):
    h = len(cells)
    if h == 1:
        return [()]
    assert h in (2, 3)
    centers = [0] if h == 2 else range(h)
    return [edges for i in centers for edges in product(*(
        tuple(product(cells[i], cells[j])) for j in range(h) if i != j
    ))]

choices = [wirings(c) for c in rows + cols]
print("row and column wiring counts:", [len(c) for c in choices], flush=True)

def canonical(edges):
    adj = [[] for _ in range(n)]
    for a, b in edges:
        adj[a].append(b)
        adj[b].append(a)
    deg = list(map(len, adj))
    layer = [v for v in range(n) if deg[v] == 1]
    leaves = len(layer)
    left = n
    while left > 2:
        assert layer
        left -= len(layer)
        nxt = []
        for v in layer:
            for w in adj[v]:
                deg[w] -= 1
                if deg[w] == 1:
                    nxt.append(w)
        layer = nxt
    def rooted(v, parent):
        return tuple(sorted(rooted(w, v) for w in adj[v] if w != parent))
    return min(rooted(v, -1) for v in layer), leaves

reps = {}
labelled = 0
for wiring in product(*choices):
    edges = tuple(chain(fixed, chain.from_iterable(wiring)))
    assert len(edges) == 23
    t, leaves = canonical(edges)
    reps.setdefault(t, (leaves, edges))
    labelled += 1
assert labelled == prod(map(len, choices)) == 62208
print("labelled, nonisomorphic, leaf histogram:", labelled, len(reps),
      sorted(Counter(l for l, _ in reps.values()).items()), flush=True)
reps = {t: v for t, v in reps.items() if v[0] >= 5}

@cache
def sizes(t):
    below = tuple(chain.from_iterable(sizes(c) for c in t))
    return (len(below)+1,) + below

def modular(q, p):
    inv = [0] + [pow((1-pow(q, k, p)) % p, -1, p) for k in range(1, n+1)]
    @cache
    def dp(t):
        f = [0, 1]
        for c in t:
            g, s = dp(c)
            h = [0] * (len(f)+len(g)-1)
            for i in range(1, len(f)):
                h[i] += f[i]*s
                for j in range(1, len(g)):
                    h[i+j] -= f[i]*g[j]
            f = [x % p for x in h]
        return f, sum(x*y for x, y in zip(f, inv)) % p
    return lambda t: dp(t)[1]

def subleading(d):
    # A closed component of size s costs s-d*[d divides s].
    # The first subleading term has total cost exactly d.
    # Record only exceptional closed sizes; ordinary d-blocks are implicit.
    exc = tuple(range(1, d)) + (2*d,)
    sigs = [()]
    for a in exc:
        cost = a if a < d else d
        sigs += [s + (a,)*k for s in tuple(sigs)
                 for k in range(1, 1+(d-sum(min(b,d) for b in s))//cost)]
    ids = {s: i for i, s in enumerate(sigs)}
    add = [[ids.get(tuple(sorted(x+y)), -1) for y in sigs] for x in sigs]
    close = {d: 0, **{a: ids[(a,)] for a in exc}}

    @cache
    def dp(t):
        f = {(1, 0): 1}
        for c in t:
            g, cut = dp(c)
            h = defaultdict(int)
            for (a, x), u in f.items():
                joins = add[x]
                for y, v in cut.items():
                    z = joins[y]
                    if z >= 0:
                        h[a, z] += u*v
                for (b, y), v in g.items():
                    z = joins[y]
                    if a+b <= 2*d and z >= 0:
                        h[a+b, z] += u*v
            f = h
        cut = defaultdict(int)
        for (a, x), v in f.items():
            if a in close:
                z = add[x][close[a]]
                if z >= 0:
                    cut[z] += v
        return f, cut

    # Integer coordinates in (1,zeta), scaled by K^d for total cost d.
    K = 6 if d == 3 else 2
    raw = {1:(2,1), 2:(1,-1)} if d == 3 else {1:(1,1), 2:(1,0), 3:(1,-1)}
    den = 3 if d == 3 else 2
    weights = {a: (x*K**a//den, y*K**a//den) for a,(x,y) in raw.items()}
    weights[2*d] = (K**d//2, 0)
    coefficient = {}
    for j, s in enumerate(sigs):
        if sum(min(a,d) for a in s) != d:
            continue
        nd, rem = divmod(n-sum(s), d)
        assert not rem
        x, y = (-1)**(n-nd-len(s)), 0
        for a in s:
            u, v = weights[a]
            x, y = x*u-y*v, x*v+y*u-(d == 3)*y*v
        coefficient[j] = x, y

    def value(t):
        counts = dp(t)[1]
        assert counts.get(0) == 1
        # The unique all-d partition gives a constant after multiplication
        # by (1-q^d)^(24/d), so it contributes no linear term.
        return tuple(sum(counts.get(j, 0)*xy[k] for j, xy in coefficient.items())
                     for k in (0, 1))
    return value

M, N = (3, 998244353), (7, 167772161)
atM, atN = modular(*M), modular(*N)
at3, at4 = subleading(3), subleading(4)

@cache
def word(t):
    return "(" + "".join(map(word, t)) + ")"

values = {}
for t in reps:
    below = sizes(t)[1:]
    assert len(below) == 23 and 12 not in below
    assert sum(a % 3 == 0 for a in below) == 7
    assert sum(a % 4 == 0 for a in below) == 5
    values[t] = at3(t), at4(t), atM(t), atN(t)

def stats(keys):
    c = Counter(keys)
    return len(c), sum(comb(k, 2) for k in c.values()), max(c.values())

print("retained trees and unordered pairs:", len(reps), comb(len(reps), 2))
print("screen: (distinct keys, matching pairs, largest class)")
for name, keys in [
    ("subleading d=3", (a for a,b,m,v in values.values())),
    ("subleading d=4", (b for a,b,m,v in values.values())),
    ("both subleading", ((a,b) for a,b,m,v in values.values())),
    ("both subleading + equal leaves", ((a,b,reps[t][0]) for t,(a,b,m,v) in values.items())),
    ("M", (m for a,b,m,v in values.values())),
    ("N", (v for a,b,m,v in values.values())),
    ("M,N", ((m,v) for a,b,m,v in values.values()))
]:
    print(name, stats(keys))
lines = sorted(f"{word(t)} {a[0]} {a[1]} {b[0]} {b[1]} {m} {v}\n"
               for t,(a,b,m,v) in values.items())
print("SHA256(code 216*c3[0,1] 16*c4[0,1] M N, sorted lines):",
      sha256("".join(lines).encode("ascii")).hexdigest(), flush=True)

# For any joint modular survivor, compute the complete integer polynomial.
D = [1]
for k in range(1, n+1):
    D = [a-b for a,b in zip(D+[0]*k, [0]*k+D)]

@cache
def exact_vector(t):
    @cache
    def forest(r):
        f = {(1, ()): 1}
        for c in r:
            h = defaultdict(int)
            for (a,x), u in f.items():
                for (b,y), v in forest(c).items():
                    s = tuple(sorted(x+y))
                    h[a+b, s] += u*v
                    h[a, tuple(sorted(s+(b,)))] += u*v
            f = h
        return f
    hist = Counter()
    for (a,x), u in forest(t).items():
        hist[tuple(sorted(x+(a,)))] += u
    assert sum(hist.values()) == 1 << 23
    out = [0]*277
    for part, u in hist.items():
        f = D[:]
        for k in part:
            for j in range(k, len(f)):
                f[j] += f[j-k]
            assert not any(f[-k:])
            del f[-k:]
        assert len(f) == len(out)
        s = (-1)**(n-len(part))*u
        for j, v in enumerate(f):
            out[j] += s*v
    for (q,p), target in zip((M,N), values[t][2:]):
        assert sum(v*pow(q,j,p) for j,v in enumerate(out)) % p == (
            prod((1-pow(q,j,p)) % p for j in range(1,n+1))*target) % p
    return tuple(out)

groups = defaultdict(list)
for t, (a,b,m,v) in values.items():
    groups[m,v].append(t)
hits = 0
for group in groups.values():
    for t, u in combinations(group, 2):
        f, g = exact_vector(t), exact_vector(u)
        if f == g:
            hits += 1
            print("COUNTEREXAMPLE:", word(t), word(u), reps[t][1], reps[u][1],
                  "D24*S coefficients from degree 0:", f)
        else:
            k = next(k for k in range(len(f)) if f[k] != g[k])
            print("modular tie separated at degree", k, f[k], g[k])
print("certified counterexamples:", hits)
```
