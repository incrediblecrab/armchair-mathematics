```python
from collections import Counter, defaultdict
from itertools import combinations
import networkx as nx
import numpy as np

def bits(x):
    while x:
        b = x & -x
        yield b.bit_length() - 1
        x ^= b

def edges(A):
    return [(u, v) for u, row in enumerate(A) for v in bits(row) if u < v]

def reach(A, live, u):
    seen = todo = 1 << u
    while todo:
        b = todo & -todo
        new = A[b.bit_length() - 1] & live & ~seen
        todo = (todo ^ b) | new
        seen |= new
    return seen

def components(A, live):
    result = []
    while live:
        c = reach(A, live, (live & -live).bit_length() - 1)
        result.append(c)
        live ^= c
    return result

def cubic_bases(n):
    # Close under simple 2-switches, allowing disconnected intermediate graphs.
    queue, seen, buckets = [], set(), defaultdict(list)
    shifts = np.arange(n)
    def insert(A):
        A = tuple(A)
        if A in seen:
            return
        seen.add(A)
        mat = (np.array(A)[:, None] >> shifts) & 1
        sq = mat @ mat
        cu = sq @ mat
        colors = list(zip(cu.diagonal().tolist(), (sq*sq).sum(1).tolist(),
                          (sq*cu).sum(1).tolist(), (cu*cu).sum(1).tolist()))
        bucket = buckets[tuple(sorted(colors))]
        g = nx.Graph()
        g.add_nodes_from((v, {"c": c}) for v, c in enumerate(colors))
        g.add_edges_from(edges(A))
        if any(nx.is_isomorphic(g, h, node_match=lambda a, b: a["c"] == b["c"])
               for h in bucket):
            return
        bucket.append(g)
        queue.append(A)
    g = nx.circular_ladder_graph(n // 2)
    insert([sum(1 << v for v in g[u]) for u in range(n)])
    for A in queue:
        for (u, v), (x, y) in combinations(edges(A), 2):
            if len({u, v, x, y}) != 4:
                continue
            for a, b in ((x, y), (y, x)):
                if (A[u] >> a | A[v] >> b) & 1:
                    continue
                H = list(A)
                for t, old, new in ((u, v, a), (v, u, b), (a, b, u), (b, a, v)):
                    H[t] ^= (1 << old) | (1 << new)
                insert(H)
    return [A for A in queue if len(components(A, (1 << n) - 1)) == 1]

def shores(cs):
    unions = [0]
    for c in cs:
        unions += [p | c for p in unions]
    return unions[1:-1]

def matchings(eligible, free):
    if not free:
        yield ()
        return
    u = (free & -free).bit_length() - 1
    rest = free ^ (1 << u)
    for v in bits(eligible[u] & rest):
        for suffix in matchings(eligible, rest ^ (1 << v)):
            yield ((u, v),) + suffix

def certify(A, M, expected, lives):
    n = len(A)
    D = list(A)
    for u, v in M:
        assert u != v and not (D[u] >> v & 1)
        D[u] |= 1 << v
    indeg = [sum(row >> v & 1 for row in D) for v in range(n)]
    degrees = Counter((row.bit_count(), indeg[u]) for u, row in enumerate(D))
    assert degrees == {(4, 3): n//2, (3, 4): n//2}
    for live in lives:
        assert all(reach(D, live, u) == live for u in bits(live))
    witnesses, dispensable = {}, []
    full = (1 << n) - 1
    for u, row in enumerate(D):
        for v in bits(row):
            H = D.copy()
            H[u] ^= 1 << v
            for live in lives:
                if not (live >> u & live >> v & 1):
                    continue
                p = reach(H, live, u)
                if not (p >> v & 1):
                    q = live ^ p
                    assert [(a, b) for a in bits(p) for b in bits(D[a] & q)] == [(u, v)]
                    witnesses[u, v] = (tuple(bits(full ^ live)), tuple(bits(p)))
                    break
            else:
                dispensable.append((u, v))
    base_heavy = [(u, v) for u, row in enumerate(A) for v in bits(row)
                  if D[u].bit_count() == 4 and indeg[v] == 4]
    actual = (sum(e in witnesses for e in M), sum(e in witnesses for e in base_heavy),
              len(base_heavy))
    assert actual == expected
    assert all(e in M or e in base_heavy for e in dispensable)
    print("best independently checked: B =", edges(A), "oriented M =", M)
    print("all", len(lives), "vertex-deletion sets passed; degree pairs (out,in) =",
          dict(degrees), "; (M witnessed, B-heavy witnessed, B-heavy total) =", actual)
    print("dispensable arcs =", dispensable)
    print("heavy witnesses, arc: (S,P), Q implicit =",
          {e: witnesses[e] for e in list(M) + base_heavy if e in witnesses})

def search(n):
    m, full = n // 2, (1 << n) - 1
    lives = [full ^ sum(1 << v for v in s)
             for k in range(3) for s in combinations(range(n), k)]
    bases = cubic_bases(n)
    assert len(bases) == {10: 19, 12: 85}[n]
    print("n =", n, "connected cubic isomorphism classes =", len(bases), flush=True)

    # A Python integer is a bitset of the 2^m orientations. Bit i of an
    # orientation selects the forward direction of matching pair i.
    count = 1 << m
    all_or = (1 << count) - 1
    zeros = [sum(1 << o for o in range(count) if not (o & f)) for f in range(count)]
    ones = [sum(1 << o for o in range(count) if (o & r) == r) for r in range(count)]
    totals, hist = Counter(), Counter()
    best = None
    for A in bases:
        eligible = [0] * n
        zero = []
        for live in lives:
            for p in shores(components(A, live)):
                q = live ^ p
                zero.append((p, q))
                for u in bits(p):
                    eligible[u] |= q
        totals["bases_with_eligible_pair"] += int(any(eligible))
        mats = list(matchings(eligible, full))
        if not mats:
            continue
        totals["bases_with_matching"] += 1
        totals["eligible_matchings"] += len(mats)
        totals["orientations"] += count * len(mats)

        # A sole base crossing uses a bridge of B-S. Delete its undirected
        # edge to enumerate both possible directed cuts, even if B-S was disconnected.
        arcs = [(u, v) for u, row in enumerate(A) for v in bits(row)]
        index = {e: i for i, e in enumerate(arcs)}
        single = []
        for u, v in edges(A):
            H = list(A)
            H[u] ^= 1 << v
            H[v] ^= 1 << u
            ends = (1 << u) | (1 << v)
            for live in lives:
                if live & ends != ends:
                    continue
                for p in shores(components(H, live)):
                    q = live ^ p
                    if p.bit_count() < 2 or q.bit_count() < 2:
                        continue  # impossible for a heavy-arc witness
                    if p & ends == 1 << u:
                        single.append((p, q, index[u, v]))
                    elif p & ends == 1 << v:
                        single.append((p, q, index[v, u]))
        masks = {p for cut in zero + single for p in cut[:2]}
        members = {p: tuple(bits(p)) for p in masks}
        base_has_strong = False
        for M in mats:
            code, src = [0]*n, [0]*n
            for i, (u, v) in enumerate(M):
                code[u], code[v] = 1 << i, 1 << (m+i)
                src[u], src[v] = ones[1 << i], zeros[1 << i]
            pack = {p: sum(code[u] for u in us) for p, us in members.items()}
            ok = all_or
            mw = [0]*m
            for p, q in zero:
                a, b = pack[p], pack[q]
                f, r = a & (b >> m), b & (a >> m)
                none = zeros[f] & ones[r]
                ok &= ~none
                if not ok:
                    break
                for i in bits(f):
                    mw[i] |= none << (1 << i)
                for i in bits(r):
                    mw[i] |= none >> (1 << i)
            if not ok:
                continue
            base_has_strong = True
            totals["matchings_with_strong_orientation"] += 1
            bh = [ok & src[u] & ~src[v] for u, v in arcs]
            bw = [0]*len(arcs)
            for p, q, j in single:
                if bh[j]:
                    a, b = pack[p], pack[q]
                    bw[j] |= bh[j] & zeros[a & (b >> m)] & ones[b & (a >> m)]
            for o in bits(ok):
                mc = sum(w >> o & 1 for w in mw)
                bc = sum(w >> o & 1 for w in bw)
                bt = sum(w >> o & 1 for w in bh)
                hist[mc, bc, bt] += 1
                score = (mc, bc-bt, bc)
                if best is None or score > best[0]:
                    directed = tuple((u, v) if o >> i & 1 else (v, u)
                                     for i, (u, v) in enumerate(M))
                    best = (score, A, directed, (mc, bc, bt))
        totals["bases_with_strong_orientation"] += int(base_has_strong)
    print("funnel =", dict(totals), "strong orientations =", hist.total())
    for name, project in (("matching arcs witnessed", lambda a,b,t: a),
                          ("base-heavy arcs witnessed", lambda a,b,t: b),
                          ("base-heavy arcs dispensable", lambda a,b,t: t-b)):
        h = Counter()
        for key, freq in hist.items():
            h[project(*key)] += freq
        print(name, "histogram =", dict(sorted(h.items())))
    print("fully witnessed matchings: (base witnessed, base heavy total) -> count =",
          {(b,t): freq for (a,b,t), freq in sorted(hist.items()) if a == m})
    print("counterexamples =", sum(freq for (a,b,t), freq in hist.items() if a == m and b == t))
    if best is not None:
        certify(*best[1:], lives)

for n in (10, 12):
    search(n)
```
