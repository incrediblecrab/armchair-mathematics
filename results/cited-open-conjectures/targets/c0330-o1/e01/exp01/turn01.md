```python
from itertools import combinations
from collections import Counter

# First slice: arbitrary incidence masks invariant as multisets under rotation of X.
# Matching endpoints may have different masks, and different matching edges may
# belong to different orbits. Core masks record nonneighbors; endpoint masks record neighbors.
def bits(m):
    while m:
        u = m & -m
        yield u.bit_length() - 1
        m -= u

def rot(m):
    return ((m << 1) & 31) | (m >> 4)

def orbits(items, step, weight):
    remaining = set(items)
    out = []
    while remaining:
        a = min(remaining)
        orb = [a]
        v = step(a)
        while v != a:
            orb.append(v)
            v = step(v)
        remaining.difference_update(orb)
        w, r = divmod(sum(map(weight, orb)), 5)
        assert not r and w > 0
        out.append((w, tuple(orb)))
    return sorted(out)

def multisets(O, limit, start=0, w=0, items=()):
    yield w, items
    for i in range(start, len(O)):
        cost, orb = O[i]
        if w + cost > limit:
            break
        yield from multisets(O, limit, i, w + cost, items + orb)

co = orbits(range(1, 32), rot, int.bit_count)
mo = orbits(((a, b) for a in range(32) for b in range(a, 32) if a or b),
            lambda p: tuple(sorted(map(rot, p))),
            lambda p: p[0].bit_count() + p[1].bit_count())

def graph(xedges, core, pairs):
    s, q = len(core), len(pairs)
    n = 5 + s + 2*q
    A = [0]*n
    def add(i, j):
        A[i] |= 1 << j
        A[j] |= 1 << i
    for i, j in xedges:
        add(i, j)
    for h, mask in enumerate(core, 5):
        for j in range(5, h):
            add(h, j)
        for j in bits(31 ^ mask):
            add(h, j)
    for i, pair in enumerate(pairs):
        u = 5+s+2*i
        add(u, u+1)
        for j, mask in enumerate(pair, u):
            for h in range(5, 5+s):
                add(j, h)
            for h in bits(mask):
                add(j, h)
    return A

def cover(A, s):
    # Every clique lies in a listed clique: fix its exceptional vertices;
    # all eligible core vertices and both eligible endpoints of one edge coexist.
    n = len(A)
    full = (1 << n)-1
    core = ((1 << s)-1) << 5
    match = full ^ (31 | core)
    out = set()
    def visit(z, common, remaining):
        c = z | (common & core)
        m = common & match
        if not m:
            out.add(c)
        while m:
            u = (m & -m).bit_length()-1
            pair = 3 << (5+s+2*((u-5-s)//2))
            out.add(c | (m & pair))
            m &= ~pair
        while remaining:
            b = remaining & -remaining
            remaining ^= b
            a = A[b.bit_length()-1]
            visit(z | b, common & a, remaining & a)
    visit(0, full, 31)
    return [c for c in out if c.bit_count() >= s]

def witness(A, s, cov):
    # Use the middle path edge plus the center as a clique C of size s+2.
    # The two outer vertices each miss at most one vertex of C, and the two
    # missed sets must be disjoint. Conversely these conditions construct a copy.
    full = (1 << len(A))-1
    for k in cov:
        size = k.bit_count()
        if size < s+2:
            continue
        if size >= s+4:
            v = list(bits(k))
            return v[:s], v[s:s+4]
        drops = (0,) if size == s+2 else (1 << i for i in bits(k))
        for drop in drops:
            c = k ^ drop
            first = None
            for y in bits(full ^ c):
                my = c & ~A[y]
                if my & (my-1):
                    continue
                if first is None:
                    first = (y, my)
                    continue
                x, mx = first
                if mx & my:
                    continue
                a = my or ((c & ~mx) & -(c & ~mx))
                b = mx or ((c & ~a) & -(c & ~a))
                return list(bits(c ^ a ^ b)), [x, a.bit_length()-1, b.bit_length()-1, y]
    return None

def nonedges(A):
    return [(u, v) for u, v in combinations(range(len(A)), 2) if not (A[u] >> v) & 1]

def after(A, s, u, v):
    B = A.copy()
    B[u] |= 1 << v
    B[v] |= 1 << u
    return witness(B, s, cover(B, s))

def split(A):
    d = sorted((m.bit_count() for m in A), reverse=True)
    t = max(i+1 for i, x in enumerate(d) if x >= i)
    return sum(d[:t]) == t*(t-1) + sum(d[t:])

def verify_copy(A, s, w):
    c, p = w
    assert len(c) == s and len(p) == 4 and len(set(c+p)) == s+4
    assert all(A[u] >> v & 1 for u,v in
               list(combinations(c,2)) + [(u,v) for u in c for v in p] + list(zip(p,p[1:])))

# Equality control: K4 joined to K3 and two disjoint edges.
control = graph([(0,1),(1,2),(0,2),(3,4)], (0,)*4, ((0,0),))
assert witness(control, 4, cover(control,4)) is None
for u,v in nonedges(control):
    B = control.copy()
    B[u] |= 1 << v
    B[v] |= 1 << u
    verify_copy(B,4,witness(B,4,cover(B,4)))
print("control edges / witnessed nonedges:", sum(x.bit_count() for x in control)//2, len(nonedges(control)))

def run():
    shapes = [
        ("empty", [], 2),
        ("cycle", [(i,(i+1)%5) for i in range(5)], 3),
        ("clique", list(combinations(range(5),2)), 6),
    ]
    for name, xe, maxm in shapes:
        count = Counter()
        near = None
        # The common s-clique for a missing core-x edge uses at most
        # omega(X[N_X(x)]) exceptional vertices and two matching endpoints.
        for m, core in multisets(co, maxm):
            s = len(core)
            if not 4 <= s <= 30:
                continue
            maxl = (5*m + 3 - len(xe)) // 5
            if maxl < 0:
                continue
            for l, pairs in multisets(mo, maxl):
                q = len(pairs)
                if q > 23:
                    continue
                gap = 5*m + 4 - len(xe) - 5*l
                assert gap > 0
                count["positive_gap"] += 1
                A = graph(xe, core, pairs)
                n = len(A)
                e = sum(a.bit_count() for a in A)//2
                rhs = s*(s-1)//2+s*(n-s)+(n-s+3)//2
                assert rhs-e == gap
                if sum(a.bit_count()==n-1 for a in A) >= s-3 or split(A):
                    continue
                cov = cover(A,s)
                if not any(c.bit_count()>=s+2 for c in cov):
                    continue
                count["structural_pass"] += 1
                missing = nonedges(A)
                if any(not any((A[u]&A[v]&c).bit_count() >= s for c in cov)
                       for u,v in missing if u<5):
                    continue
                count["common_clique_pass"] += 1
                if witness(A,s,cov) is not None:
                    continue
                count["also_H_free"] += 1
                # Inter-pair additions already have the original core as center.
                incident = [(u,v) for u,v in missing if u<5]
                failures = sum(after(A,s,u,v) is None for u,v in incident)
                if near is None or failures < near[0]:
                    near = (failures, len(incident), s, q, m, l, gap)
                if failures == 0:
                    cert = {}
                    for u,v in missing:
                        if u < 5:
                            w = after(A,s,u,v)
                        else:
                            mate = lambda j: 5+s+((j-5-s)^1)
                            w = (list(range(5,5+s)), [mate(u),u,v,mate(v)])
                        B = A.copy()
                        B[u] |= 1<<v
                        B[v] |= 1<<u
                        verify_copy(B,s,w)
                        cert[u,v] = w
                    print("COUNTEREXAMPLE:", name, "s,q,n,e,rhs",s,q,n,e,rhs,
                          "missing core masks", core, "matching adjacency masks", pairs,
                          "X edges", xe, "all addition certificates", cert, flush=True)
                    return
        print(name, dict(count), "closest (failed,incident,s,q,m,l,gap)", near, flush=True)
run()
```
