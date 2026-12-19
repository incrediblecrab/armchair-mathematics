```python
from itertools import combinations, product

V = range(20)
H = range(6)
X = range(6, 20)
def rot(v):
    if v < 6: return (v + 1) % 6
    if v < 8: return 6 + (v - 6 + 1) % 2
    b = 8 if v < 14 else 14
    return b + (v - b + 1) % 6

def orbit(t):
    out = set()
    while t not in out:
        out.add(t)
        t = tuple(sorted(map(rot, t)))
    return sorted(out)

edges = sorted({min(orbit(e)) for e in combinations(X, 2)})
groups = [orbit(e) for e in edges]
idx = {e:i for i,g in enumerate(groups) for e in g}
assert len(groups) == 17 and len(idx) == 91
triples = sorted({min(orbit(t)) for t in combinations(V, 3)})
print("Edge-bit representatives, low bit first:", edges)

def link(a, u, v):
    a[u] |= 1 << v
    a[v] |= 1 << u

# Choices F,2,3 retain the full triple, its distance-2 pair,
# or its antipodal pair, respectively.
def base(b, c):
    a = [0]*20
    for j in H:
        link(a, j, (j+1)%6)
    for start, n, offsets in [
        (6, 2, (0,2,4)),
        (8, 6, {"F":(0,1,3), "2":(1,3), "3":(0,3)}[b]),
        (14,6, {"F":(0,1,4), "2":(0,4), "3":(1,4)}[c]),
    ]:
        for j in range(n):
            for d in offsets:
                link(a, start+j, (j+d)%6)
    return a

def path6(a, allowed, starts):
    def extend(u, left, avail):
        if left == 1: return (u,)
        cand = a[u] & avail
        rest = avail & ~a[u]
        while cand:
            bit = cand & -cand
            cand ^= bit
            p = extend(bit.bit_length()-1, left-1, rest)
            if p: return (u,) + p
    for s in starts:
        p = extend(s, 6, allowed & ~(1 << s))
        if p: return p

def graph(a, m):
    g = a.copy()
    for i, group in enumerate(groups):
        if m >> i & 1:
            for u,v in group: link(g,u,v)
    return g

# Bit position m represents graph mask m, so these operations
# enumerate all 131072 assignments in parallel.
M = 1 << len(groups)
ALL = (1 << M) - 1
on = [(ALL // ((1 << (1<<i)) + 1)) << (1<<i) for i in range(len(groups))]
off = [ALL ^ z for z in on]
assert all(z.bit_count() == M//2 for z in on)

def nondominating_masks(a):
    keep = ALL
    for t in triples:
        tb = sum(1 << u for u in t)
        covered = tb
        for u in t: covered |= a[u]
        if covered & 63 != 63: continue
        dom = ALL
        for v in X:
            if covered >> v & 1: continue
            hit = 0
            for u in t:
                if u >= 6: hit |= on[idx[tuple(sorted((u,v)))]]
            dom &= hit
            if not dom: break
        keep &= ~dom
    return keep

def local_masks(a):
    keep = ALL
    forced = []
    for i,(u,v) in enumerate(edges):
        verts = (*H,u,v)
        allowed = sum(1 << w for w in verts)
        g = a.copy()
        for value in (0,1):
            if value: link(g,u,v)
            if path6(g, allowed, verts):
                keep &= off[i] if value else on[i]
                forced.append((i,1-value))
    return keep, forced

def filter_paths(a, pending):
    good = []
    nwitness = 0
    while pending:
        low = pending & -pending
        m = low.bit_length()-1
        g = graph(a,m)
        p = path6(g, (1<<20)-1, (0,6,8,14))
        if p is None:
            good.append(m)
            pending ^= low
            continue
        assert all(bool(g[u] >> v & 1) == (j == i+1)
                   for i,u in enumerate(p) for j,v in enumerate(p) if i < j)
        same = ALL
        for e in combinations(sorted(v for v in p if v >= 6), 2):
            i = idx[e]
            same &= on[i] if m >> i & 1 else off[i]
        pending &= ~same
        nwitness += 1
    return good, nwitness

results = {}
print("variant | no dominating triple | local P6 filter | both preliminary filters | full P6-free and no dominating triple | path witnesses used")
for b,c in product(("F","2","3"), repeat=2):
    a = base(b,c)
    nd = nondominating_masks(a)
    local, forced = local_masks(a)
    pending = nd & local
    good, n = filter_paths(a,pending)
    results[b,c] = good
    print(b+c, nd.bit_count(), local.bit_count(), pending.bit_count(), len(good), n, flush=True)
    print("  forced (bit,value):", forced, "survivor masks:", good[:40], flush=True)
print("TOTAL masks:", 9*M, "survivors:", sum(map(len,results.values())))
```
