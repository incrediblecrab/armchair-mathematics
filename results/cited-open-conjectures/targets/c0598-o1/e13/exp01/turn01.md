```python
from itertools import combinations_with_replacement, product
from collections import Counter, deque
from functools import lru_cache
from time import monotonic

def bits(m):
    while m:
        b = m & -m
        yield b.bit_length() - 1
        m ^= b

def graph(rows):
    a = list(rows)
    for j, row in enumerate(rows):
        for i in bits(row):
            a[i] |= 1 << j
    return a

def paths(a, limit):
    p = [[] for _ in range(limit + 1)]
    p[0].append((0, 0, 0))
    def visit(v, first, used, ban, length):
        closed = ban | a[v]
        p[length].append((used, first, closed))
        if length < limit:
            for w in bits(a[v] & ~ban):
                visit(w, first, used | (1 << w), closed | (1 << w), length + 1)
    for v in range(len(a)):
        visit(v, 1 << v, 1 << v, 1 << v, 1)
    return p

def splits(p, total, lengths):
    for l in lengths:
        for u, x, closed in p[l]:
            for v, y, _ in p[total-l]:
                if not closed & v:
                    yield u | v, x, y

def cube(columns, universe, mask, pattern):
    z = universe
    for i in bits(mask):
        z &= columns[i] if pattern >> i & 1 else ~columns[i]
    return z

def arena(rows):
    a = graph(rows)
    n = len(a)
    h = [row | (1 << i) for i, row in enumerate(a)]
    p = paths(a, 5)
    raw = (1 << (1 << n)) - 1
    cols = [(raw // ((1 << (1 << i)) + 1)) << (1 << i) for i in range(n)]
    legal = cols[0] | cols[1] | cols[2] | cols[3]
    # Delete one exterior vertex from a hypothetical induced P6.
    for mask, anchors in {(m, x | y) for m,x,y in splits(p, 5, range(3))}:
        legal &= ~cube(cols, raw, mask, anchors)
    types = tuple(bits(legal))
    t = len(types)
    ext = (1 << t) - 1
    ec = [sum(1 << j for j,s in enumerate(types) if s >> i & 1)
          for i in range(n)]
    @lru_cache(None)
    def group(m, x):
        return cube(ec, ext, m, x)
    # Delete two consecutive exterior vertices. The remaining two
    # anticomplete path segments have total order four (one may be empty).
    bans = {}
    for m,x,y in set(splits(p, 4, range(5))):
        left, right = group(m,x), group(m,y)
        if left and right:
            bans[left] = bans.get(left,0) | right
    bad = [0]*t
    for left,right in bans.items():
        for j in bits(left):
            bad[j] |= right
    assert all(not (row >> j & 1) for j,row in enumerate(bad))
    nbr = [v | (w << n) for v,w in zip(h,ec)]
    nbr += [s | ((ext ^ b) << n) for s,b in zip(types,bad)]
    C = list(combinations_with_replacement(range(n),3))
    ix = {c:j for j,c in enumerate(C)}
    step = [list(bits(v)) for v in h]
    moves = [tuple(sorted({ix[tuple(sorted(d))] for d in
                           product(step[i],step[j],step[k])})) for i,j,k in C]
    return types,nbr,C,ix,moves

def game(nbr,C,moves,required=()):
    full = (1 << len(nbr))-1
    s = [full & ~(nbr[i] | nbr[j] | nbr[k]) for i,j,k in C]
    history = [s]
    while True:
        if any(not (s[c] >> r & 1) for c,r in required):
            return None
        unions = {0:0}
        for z in set(s):
            if z:
                u = 0
                for r in bits(z):
                    u |= nbr[r]
                    if u == full:
                        break
                unions[z] = u
        pre = [unions[z] for z in s]
        new = []
        for z,options in zip(s,moves):
            if z:
                for d in options:
                    z &= pre[d]
                    if not z:
                        break
            new.append(z)
        if new == s:
            return history
        history.append(new)
        s = new

def seeds():
    seen = set()
    raw, canonical, free = Counter(),Counter(),Counter()
    result = []
    for diag in range(4):
        sq = (0,1,2 | (diag & 1),5 | (diag & 2))
        for distinct in (False,True):
            key = (diag,8+int(distinct))
            for e in range(64 if distinct else 4):
                if distinct:
                    rows = sq+(1,18,20 | ((e&1)<<5),
                               24 | ((e&2)<<4) | ((e&4)<<4),
                               40 | ((e&8)<<1) | ((e&16)<<2) | ((e&32)<<2))
                else:
                    rows = sq+(1,18,20 | ((e&1)<<5),56 | ((e&2)<<5))
                raw[key] += 1
                a = graph(rows)
                perm = list(range(len(a)))
                if distinct:
                    perm[7],perm[8] = 8,7
                else:
                    perm[1],perm[3],perm[5],perm[7] = 3,1,7,5
                other = tuple(sum(1<<i for i in range(j)
                                  if a[perm[j]] >> perm[i] & 1)
                              for j in range(len(a)))
                canon = min(rows,other)
                if canon in seen:
                    continue
                seen.add(canon)
                canonical[key] += 1
                if paths(a,6)[6]:
                    continue
                free[key] += 1
                omit = [tuple(j for j in range(4) if j!=i) for i in range(4)]
                req = [(omit[i],4+i) for i in range(4)]
                if distinct:
                    req.append((omit[3],8))
                result.append((rows,tuple(sorted(req))))
    print("seed counts (diagonal bits 02,13; order): labeled, symmetry-reduced, P6-free")
    for k in sorted(raw):
        print(k,raw[k],canonical[k],free[k])
    return result

def analyze(rows,req):
    n = len(rows)
    types,nbr,C,ix,moves = arena(rows)
    known = {(ix[c],r) for c,r in req}
    relaxed = game(nbr,C,moves,known)
    if relaxed is None:
        return "closed", ()
    w = relaxed[-1]
    mask = (1<<n)-1
    actual = game([z & mask for z in nbr[:n]],C,moves)
    if any(actual[-1]):
        assert all(actual[-1])
        print("CANDIDATE earlier-neighbor masks",rows,
              "oriented induced paths", [len(p) for p in paths(graph(rows),6)[1:]],
              "actual 3-cop round totals",[sum(map(int.bit_count,s)) for s in actual],
              "minimum final fiber",min(z.bit_count() for z in actual[-1]),flush=True)
        return "candidate", ()
    # Branch on a move that decreases the concrete evasion rank for every
    # existing reply. Never demand a fresh witness if an old one can reply.
    best = None
    for c,r in sorted(known):
        rank = next(i for i,s in enumerate(actual) if not (s[c] >> r & 1))
        assert rank > 0
        for d in moves[c]:
            if nbr[r] & actual[rank-1][d]:
                continue
            replies = nbr[r] & w[d]
            assert replies
            if any((d,v) in known for v in bits(replies & mask)):
                continue
            score = (replies.bit_count(), (replies >> n).bit_count(),rank,c,r,d)
            if best is None or score < best[0]:
                best = (score,d,replies)
    assert best is not None
    _,d,replies = best
    children = []
    for v in bits(replies):
        old = v<n
        child = rows if old else rows+(types[v-n],)
        needed = tuple(sorted(req+((C[d],v if old else n),)))
        children.append((child,needed))
    return "split",children

roots = seeds()
start = monotonic()
queue = deque()
summary = Counter()
for rows,req in roots:
    status,children = analyze(rows,req)
    key = ((rows[2]&1) | (rows[3]&2),len(rows),status)
    summary[key] += 1
    queue.extend(children)
print("root results",sorted(summary.items()),"child obligations",len(queue),flush=True)

seen = set()
counts = Counter()
pending = Counter()
first_pending = None
while queue:
    rows,req = queue.popleft()
    node = rows,req
    if node in seen:
        continue
    seen.add(node)
    if len(rows)>12 or monotonic()-start>215 or sum(counts.values())>=5000:
        pending[len(rows)] += 1
        if first_pending is None:
            first_pending = node
        continue
    status,children = analyze(rows,req)
    counts[len(rows),status] += 1
    queue.extend(children)
print("descendants by order/status",sorted(counts.items()))
print("unresolved distinct frontier by order",sorted(pending.items()))
print("first unresolved (earlier-neighbor masks, required (cop triple,robber) states)",first_pending)
```
