```python
from collections import Counter, defaultdict, deque

# alpha_1 is short. Points are in the ordered simple-coroot basis.
O = (0, 0)
roots = ((1, 0), (0, 1), (1, 1), (2, 1), (3, 1), (3, 2))
dirs  = ((1, 0), (0, 1), (1, 3), (2, 3), (1, 1), (1, 2))
w0 = (1, 2) * 3

def s(i, p):
    u, v = p
    if i == 0: return (u + 1 - v, 2 - v)  # highest root pairs to v
    if i == 1: return (v - u, v)
    return (u, 3*u - v)

def act(word, p):
    for i in reversed(word):
        p = s(i, p)
    return p

def geometric_length(p):
    u, v = p
    a, b = 2*u - v, 2*v - 3*u
    vals = (i*a + j*b for i, j in roots)
    return sum(abs(k) - (k > 0) for k in vals)

tops = sorted((10*a + 6*b, a, b) for a in range(6) for b in range(6))
limit = tops[-1][0]
# Shortest simple-reflection words taking 0 to p are coset minima.
length = {O: 0}
parent = {}
queue = deque([O])
while queue:
    p = queue.popleft()
    if length[p] == limit:
        continue
    for i in range(3):
        v = s(i, p)
        if v not in length:
            length[v] = length[p] + 1
            parent[v] = (i, p)
            queue.append(v)
assert all(geometric_length(p) == h for p, h in length.items())

def maxword(p):
    word = []
    while p != O:
        i, p = parent[p]
        word.append(i)
    return tuple(word) + w0

def det(p, q):
    return p[0]*q[1] - p[1]*q[0]

def polygon(lam):
    # Independent integer convex-hull enumeration.
    orbit = {lam}
    todo = [lam]
    while todo:
        p = todo.pop()
        for i in (1, 2):
            v = s(i, p)
            if v not in orbit:
                orbit.add(v)
                todo.append(v)
    if len(orbit) == 1:
        return orbit
    def cross(a, b, c):
        return det((b[0]-a[0], b[1]-a[1]), (c[0]-a[0], c[1]-a[1]))
    def half(points):
        h = []
        for p in points:
            while len(h) >= 2 and cross(h[-2], h[-1], p) <= 0:
                h.pop()
            h.append(p)
        return h[:-1]
    pts = sorted(orbit)
    hull = half(pts) + half(reversed(pts))
    edges = list(zip(hull, hull[1:] + hull[:1]))
    return {(u, v) for u in range(pts[0][0], pts[-1][0]+1)
            for v in range(min(y for x,y in pts), max(y for x,y in pts)+1)
            if all(cross(r, t, (u,v)) >= 0 for r,t in edges)}

INF = limit + 1
totals = Counter()
all_dist = Counter()
all_q = Counter()
examples = {}
print("Per top: (a,b), dim, #cosets, max defect, zero-base distance histogram (inf=no reachable positive)")
for D, a, b in tops:
    lam = (2*a + b, 3*a + 2*b)
    anti = (-lam[0], -lam[1])
    top = maxword(anti)
    assert len(top) == D + 6
    assert all(act(top, p) == (anti[0]-p[0], anti[1]-p[1])
               for p in (O, (1,0), (0,1)))  # top = t_{-lambda} w0
    P = {O}
    for i in reversed(top):
        P |= {s(i, p) for p in P}
    assert P == polygon(lam)

    lines = [defaultdict(list) for d in dirs]
    for p in P:
        for d, buckets in zip(dirs, lines):
            buckets[det(d, p)].append(p)
    counts, q, up = {}, {}, {}
    for p in P:
        strings = [buckets[det(d, p)] for d, buckets in zip(dirs, lines)]
        counts[p] = tuple(len(line)-1 for line in strings)
        q[p] = sum(counts[p]) - D
        assert q[p] >= 0 and q[p] % 2 == 0
        nbr = [v for line in strings for v in line if v != p]
        assert len(set(nbr)) == len(nbr)
        assert all(length[v] != length[p] for v in nbr)
        assert sum(length[v] < length[p] for v in nbr) == length[p]
        up[p] = sorted(v for v in nbr if length[v] > length[p])

    dist, successor = {}, {}
    for p in sorted(P, key=length.get, reverse=True):
        if q[p] > 0:
            dist[p] = 0
        else:
            reachable = [v for v in up[p] if dist[v] != INF]
            if reachable:
                v = min(reachable, key=lambda v: (dist[v], length[v], v))
                dist[p], successor[p] = dist[v]+1, v
            else:
                dist[p] = INF

    hist = Counter(dist[p] for p in P if q[p] == 0)
    all_dist.update(hist)
    all_q.update(q.values())
    totals["intervals"] += 1
    totals["cosets_with_top_counted"] += len(P)
    totals["tops_with_positive_defect"] += any(q.values())
    totals["tops_with_witness"] += any(2 <= h < INF for h in hist)
    print((a,b), D, len(P), max(q.values()),
          {("inf" if h == INF else h): n for h,n in sorted(hist.items())})

    for p in sorted(P, key=lambda v: (length[v], v)):
        if not 1 <= dist[p] < INF:
            continue
        kind = "witness" if dist[p] >= 2 else "direct_positive_example"
        if kind in examples:
            continue
        path = [p]
        while dist[path[-1]]:
            path.append(successor[path[-1]])
        def row(v):
            return (v, length[v], counts[v], q[v])
        examples[kind] = dict(
            lambda_fundamental=(a,b), top_word=top,
            base_maxword=maxword(p), positive_maxword=maxword(path[-1]),
            shortest_path=[row(v) for v in path],
            all_upward_neighbors=[row(v) for v in up[p]])

print("TOTAL", dict(totals))
print("DEFECT_HIST", sorted(all_q.items()))
print("ZERO_BASE_DISTANCE_HIST", {("inf" if h == INF else h): n for h,n in sorted(all_dist.items())})
print("Line-count order:", dirs, "; rows = (simple-coroot coordinates, min length, six counts excluding self, defect)")
if "witness" in examples:
    print("WITNESS", examples["witness"])
elif "direct_positive_example" in examples:
    print("NO WITNESS; DIRECT POSITIVE EXAMPLE", examples["direct_positive_example"])
else:
    print("NO WITNESS; no zero base reaches any positive defect.")
```
