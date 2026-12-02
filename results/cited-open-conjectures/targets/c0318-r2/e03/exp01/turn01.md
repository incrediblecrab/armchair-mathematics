```python
from functools import cache
from collections import defaultdict, deque, Counter

n = 13
chords = [(a, b) for a in range(n) for b in range(a + 2, n)
          if (a, b) != (0, n - 1)]
bit = {e: 1 << j for j, e in enumerate(chords)}
def edge(a, b):
    return tuple(sorted((a % n, b % n)))

@cache
def triang(a, b):
    if b - a <= 2:
        return (0,)
    return tuple(x | y | bit.get((a, k), 0) | bit.get((k, b), 0)
                 for k in range(a + 1, b)
                 for x in triang(a, k) for y in triang(k, b))

def bits(x):
    while x:
        b = x & -x
        yield b
        x ^= b

def indices(x):
    return (b.bit_length() - 1 for b in bits(x))

T = sorted(triang(0, 12))
assert len(T) == len(set(T)) == 58786 and all(x.bit_count() == 10 for x in T)
e0, e1 = (0, 2), (1, 3)
rot = {b: bit[edge(a + 1, c + 1)] for (a, c), b in bit.items()}
A = [x for x in T if x & bit[e0]]
B = [sum(rot[b] for b in bits(x)) for x in A]
O = [x for x in T if not x & (bit[e0] | bit[e1])]
m = len(A)
ALL = (1 << m) - 1
assert m == 16796 and set(B) == {x for x in T if x & bit[e1]}
assert all(not x & y for x, y in zip(A, B)) and len(O) == 25194

def columns(star):
    c = dict.fromkeys(bit.values(), 0)
    for i, t in enumerate(star):
        v = 1 << i
        for b in bits(t):
            c[b] |= v
    return c

def hits(t, c):
    z = 0
    for b in bits(t):
        z |= c[b]
    return z

ca, cb = columns(A), columns(B)
ha = [hits(t, ca) for t in O]
hb = [hits(t, cb) for t in O]
degree = [m - (a | b).bit_count() for a, b in zip(ha, hb)]

def retained(ids):
    l = r = ALL
    for i in ids:
        l &= ha[i]
        r &= hb[i]
    return l, r

def mincover(l, r):
    adj = {u: r & ~hits(A[u], cb) for u in indices(l)}
    lm, rm = {}, {}
    ul, fr = l, r
    for u in sorted(adj, key=lambda u: adj[u].bit_count()):
        opts = adj[u] & fr
        if opts:
            b = opts & -opts
            v = b.bit_length() - 1
            lm[u], rm[v] = v, u
            ul ^= 1 << u
            fr ^= b
    while ul and fr:
        q = deque(indices(ul))
        zl, unseen, pred = ul, r, {}
        end = None
        while q and end is None:
            u = q.popleft()
            new = adj[u] & unseen
            avail = new & fr
            if avail:
                end = (avail & -avail).bit_length() - 1
                pred[end] = u
                break
            unseen ^= new
            for v in indices(new):
                pred[v] = u
                w = rm[v]
                zl |= 1 << w
                q.append(w)
        if end is None:
            kl, kr = l ^ zl, r ^ unseen
            break
        fr ^= 1 << end
        v = end
        while True:
            u = pred[v]
            old = lm.get(u)
            lm[u], rm[v] = v, u
            if old is None:
                ul ^= 1 << u
                break
            v = old
    else:
        kl, kr = (l, 0) if not ul else (0, r)
    assert kl.bit_count() + kr.bit_count() == len(lm) == len(rm)
    assert all(rm[v] == u and adj[u] & (1 << v) for u, v in lm.items())
    assert all(not (adj[u] & ~kr) for u in indices(l & ~kl))
    return kl, kr

def solve(panel, selector, ids, l, r):
    kl, kr = mincover(l, r)
    k = kl.bit_count() + kr.bit_count()
    size = len(ids) + l.bit_count() + r.bit_count() - k
    if size > m:
        pm = sum(bit[e] for e in panel)
        traces = {O[i] & pm for i in ids}
        assert all(x & y for x in traces for y in traces)
        assert all(not ((l & ~ha[i]) | (r & ~hb[i])) for i in ids)
        print("COUNTEREXAMPLE", panel, selector, "Y,L,R,K,size",
              len(ids), l.bit_count(), r.bit_count(), k, size)
        print("K masks in numeric A order; B is its +1 rotation:", hex(kl), hex(kr))
        raise SystemExit
    return k, size

def pack(ids):
    # Assign outsiders to distinct rotation pairs disjoint from them at BOTH ends.
    # A full assignment bounds every completion of every subset of this seed.
    free = ALL
    for j, i in enumerate(sorted(ids, key=lambda i: (degree[i], i))):
        opts = free & ~(ha[i] | hb[i])
        if not opts:
            return j
        b = opts & -opts
        free ^= b
    return len(ids)

base = ((2, 4), (3, 5), (5, 8), (8, 10), (10, 12))
groups = defaultdict(list)
for i, t in enumerate(O):
    tr = sum(1 << j for j, e in enumerate(base) if t & bit[e])
    if tr.bit_count() >= 3:
        groups[tr].append(i)
ids = sorted(i for g in groups.values() for i in g)
l, r = retained(ids)
k, sz = solve(base, "all majority", ids, l, r)
print("BASE trace mask:count", sorted((tr, len(g)) for tr, g in groups.items()))
print("BASE Y,L,R,empty_pairs,rotation_upper,K,exact,outsiders_packed",
      len(ids), l.bit_count(), r.bit_count(), m - (l | r).bit_count(),
      len(ids) + (l | r).bit_count(), k, sz, pack(ids), flush=True)

gs = [(tr, len(g), *retained(g)) for tr, g in sorted(groups.items())]
tested = survived = 0
best = (-1, ())
def subsets(start, sel, y, l, r):
    global tested, survived, best
    for j in range(start, len(gs)):
        tr, w, a, b = gs[j]
        s, yy, ll, rr = sel + (tr,), y + w, l & a, r & b
        upper = yy + (ll | rr).bit_count()
        tested += 1
        best = max(best, (upper, s))
        if upper > m:
            survived += 1
            solve(base, s, [i for t in s for i in groups[t]], ll, rr)
        subsets(j + 1, s, yy, ll, rr)
subsets(0, (), 0, ALL, ALL)
print("BASE nonempty trace selections, passing rotation screen, largest rotation upper and selector:",
      tested, survived, best, flush=True)

panels = {base}
for j in range(5):
    for e in set(chords) - set(base) - {e0, e1}:
        panels.add(tuple(sorted(base[:j] + base[j+1:] + (e,))))
for sign in (-1, 1):
    for shift in range(n):
        panels.add(tuple(sorted(edge(sign*a + shift, sign*b + shift) for a, b in base)))
stats = Counter()
best = (-1, ())
for p in sorted(panels):
    pm = sum(bit[e] for e in p)
    ids = [i for i, t in enumerate(O) if (t & pm).bit_count() >= 3]
    l, r = retained(ids)
    upper = len(ids) + (l | r).bit_count()
    stats["panels"] += 1
    stats["empty seeds"] += not ids
    best = max(best, (upper, p))
    if upper > m:
        stats["passed rotation screen"] += 1
        solve(p, "all majority", ids, l, r)
    stats["all outsiders assigned distinct disjoint pairs"] += pack(ids) == len(ids)
print("PANEL SWEEP", dict(stats), "largest rotation upper and panel", best)
```
