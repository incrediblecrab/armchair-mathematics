```python
from pathlib import Path
from functools import lru_cache
from collections import Counter
import json
import sympy as sp

work = Path("/tmp/resonant_comets_p04jo2pk")
cmp = json.loads((work / "comparators.json").read_text())

def build(t, k, d, via_leaf):
    G = []
    def add(parent=None):
        v = len(G)
        G.append([])
        if parent is not None:
            G[parent].append(v)
            G[v].append(parent)
        return v
    def handle():
        hub = c = add()
        for _ in range(k):
            add(hub)
        for _ in range(d):
            c = add(c)
        return c
    c = handle()
    for i in range(t):
        center = add(add(c))
        leaves = [add(center) for _ in range(t-1)]
        if i == 0:
            a = leaves[0] if via_leaf else center
    c = handle()
    for _ in range(t-1):
        add(c)
    center = add(c)
    b = [add(center) for _ in range(t)][0]
    G[a].append(b)
    G[b].append(a)
    return G, a, b

def root(G, v, p=-1):
    return tuple(sorted(root(G, u, v) for u in G[v] if u != p))

@lru_cache(None)
def size(code):
    return 1 + sum(map(size, code))

def canonical(G):
    n = len(G)
    par = [-1]*n
    order = [0]
    for v in order:
        for u in G[v]:
            if u != par[v]:
                par[u] = v
                order.append(u)
    assert len(order) == n
    sz = [1]*n
    for v in reversed(order[1:]):
        sz[par[v]] += sz[v]
    centers = [v for v in order if 2*(n-sz[v]) <= n and
               all(2*sz[u] <= n for u in G[v] if u != par[v])]
    return min(root(G, v) for v in centers), par, sz

y = sp.Symbol("y")
Y = sp.Poly(y, y, domain=sp.ZZ)
ONE = Y**0

@lru_cache(None)
def head_polys(code):
    P, D = ONE+Y, ONE
    for ch in code:
        h, e = head_polys(ch)
        P, D = P*h-Y*D*e, D*h
    return P, D

@lru_cache(None)
def energy(code):
    p, e = head_polys(code)
    candidates = []
    for f, m in (p-Y*e).factor_list()[1]:
        rs = [iv for iv, mult in f.intervals(eps=sp.Rational(1, 2**64))
              if 0 < iv[0] <= iv[1] < 1]
        if rs:
            candidates.append((rs[0], tuple(map(int, f.all_coeffs()))))
    if not candidates:
        return None
    candidates.sort()
    assert len(candidates) == 1 or candidates[0][0][1] < candidates[1][0][0]
    return candidates[0][1]  # the first (0,1) root of this irreducible factor

def old_head_join(G):
    n = len(G)
    for u, adj in enumerate(G):
        if len(adj) < 3:
            continue
        for first in adj:
            v, prev, dist = first, u, 1
            while len(G[v]) == 2:
                w, z = G[v]
                v, prev, dist = (z if w == prev else w), v, dist+1
            if v <= u or len(G[v]) < 3 or n-dist+1 > 20:
                continue
            H, J = root(G, u, first), root(G, v, prev)
            h, j = sorted((size(H), size(J)))
            if 5 <= h < j <= 10 and energy(H) is not None and energy(H) == energy(J):
                return True
    return False

Q = 1 << 50
@lru_cache(None)
def radius(code):
    def pd(c, m):
        p, d = m, 1
        for ch in c:
            h, e = pd(ch, m)
            if h <= 0:
                return -1, 0
            p, d = p*h - ((d*e) << 100), d*h
            if p <= 0:
                return -1, 0
        return p, d
    l, r = 0, size(code)*Q
    while r-l > 1:
        m = (r+l)//2
        if pd(code, m)[0] > 0:
            r = m
        else:
            l = m
    return l

def old_offcenter(G, par, sz, a, b):
    # The earlier unequal-radius enumeration could only retain these splits.
    n = len(G)
    j = cmp["winners"][str(n)]
    p, u, v = cmp["roots"][str(n)][j]
    for w in range(1, n):
        if min(sz[w], n-sz[w]) < n//2-1 or {w,par[w]} == {a,b}:
            continue
        H, J = root(G, w, par[w]), root(G, par[w], w)
        h, j0 = radius(H), radius(J)
        tests = [abs(h-j0)]
        if (max(tests)-1) << p <= (u-v+1)*Q:
            tests += [radius(tuple(sorted(S+((),))))-r for S, r in ((H,h),(J,j0))]
        if (max(tests)-1) << p > (u-v+1)*Q:
            continue
        assert (max(tests)+1) << p < (u-v-1)*Q
        assert abs(h-j0) > 1
        return True
    return False

# Equal limb radii r imply lambda2 < r: interlace at a, then use
# P_T(r)=-D_a(r)D_b(r)<0 to rule out equality. This intrinsic center
# edge is unique (two such edges violate one-vertex interlacing).
# Its unequal limb sizes exclude every reflected even-order comet or
# redistribution; no vertex-center tree can be isomorphic either.
rows, totals, summary = [], Counter(), {}
for n in range(22, 200, 2):
    seen = set()
    counts = Counter()
    for t in range(2, 13):
        s = (n-t*(t+3))//2-1
        for k in range(s+1):
            d = s-k
            for via in (0, 1):
                G, a, b = build(t, k, d, via)
                assert len(G) == n
                key, par, sz = canonical(G)
                if key in seen:
                    counts["isomorphic duplicate"] += 1
                    continue
                seen.add(key)
                hA = d+1+k+t*(t+1)
                hB = d+1+k+2*t
                assert hA+hB == n and hA > hB
                if n == 36:
                    reason = "turn 1"
                elif n <= 28 and 9 <= hB < hA <= 14:
                    reason = "previous resonant edge enumeration"
                elif n <= 34 and old_offcenter(G, par, sz, a, b):
                    reason = "previous unequal-radius join on another cut"
                elif old_head_join(G):
                    reason = "previous matched heads"
                else:
                    reason = "new"
                    rows.append((n,t,k,d,via))
                counts[reason] += 1
    totals.update(counts)
    summary[n] = dict(counts)

(work/"cases.json").write_text(json.dumps(rows))
print("classifications:", dict(totals))
for n in (22,24,26,28,30,32,34,36,38,100,198):
    print(n, summary[n])
print("new by t:", sorted(Counter(r[1] for r in rows).items()))
print("maximum handle length:", max(r[3] for r in rows))
```
