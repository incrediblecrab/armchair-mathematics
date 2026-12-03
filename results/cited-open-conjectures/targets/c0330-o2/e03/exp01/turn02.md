```python
from itertools import combinations
from collections import Counter

# The only surviving B=F[D] is a P3 plus isolates. Write A=G[X].
# Every cut row has size <= min(2,deg_A(x)). If L is the cut size,
# 37 <= 7+21-e(A)+2+L gives L >= 7+e(A).
# L <= min(14,2e(A)), so e(A)=7, L=14 and all seven A-degrees are 2.
# Hence A is C7 or C3+C4. Each row is a two-cover of the P3:
# either its two leaves or its middle vertex together with another vertex.
# The middle vertex has capacity 5. All s-1 isolates of B must be hit.
def cut_rows(s):
    isolates = s - 1
    for t in range(isolates, 6):
        for positions in combinations(range(7), t):
            rows = [(9, 10)] * 7
            def assign(j, seen):
                if isolates - seen > t - j:
                    return
                if j == t:
                    yield tuple(rows)
                    return
                # P3 middle=8, leaves=9,10; label isolates in first-use order.
                for z in range(9, 11 + min(isolates, seen + 1)):
                    rows[positions[j]] = (8, z)
                    yield from assign(j + 1, seen + (z == 11 + seen))
            yield from assign(0, 0)

def bits(m):
    while m:
        b = m & -m
        yield b.bit_length() - 1
        m ^= b

def make_F(s, cycles, rows):
    n = s + 10
    A = {tuple(sorted((x, cycle[(j+1) % len(cycle)])))
         for cycle in cycles for j, x in enumerate(cycle)}
    edges = (set(combinations(range(7), 2)) - A) | {(x, 7) for x in range(7)}
    edges.update([(8, 9), (8, 10)])
    edges.update((x, y) for x, row in enumerate(rows) for y in row)
    f = [0]*n
    for x, y in edges:
        f[x] |= 1 << y
        f[y] |= 1 << x
    assert len(edges) == 37 and min(a.bit_count() for a in f) >= 1
    assert max(a.bit_count() for a in f) == 7
    return f, sorted(edges)

def omissions(f):
    n = len(f)
    full = (1 << n) - 1
    # Cover >=26 original edges with O: the repair accounts for at most
    # one more, and the path complement accommodates at most ten.
    eligible = [i for i, a in enumerate(f) if a.bit_count() >= 26 - 3*7]
    records = []
    for O in combinations(eligible, 4):
        keep = full ^ sum(1 << x for x in O)
        adj = tuple((a & keep) if keep >> i & 1 else 0
                    for i, a in enumerate(f))
        e = sum(a.bit_count() for a in adj)//2
        if e <= 11:
            active = sum(1 << i for i, a in enumerate(adj) if a)
            if active.bit_count() <= 8:
                records.append((keep, adj, e, active))
    return records

def witness(records, g=None):
    for keep, adj, e, active in records:
        if g is None:
            if e > 10:
                continue
        else:
            x, y = g
            ends = (1 << x) | (1 << y)
            if keep & ends != ends:
                continue
            if adj[x] == 1 << y:
                active ^= 1 << x
            if adj[y] == 1 << x:
                active ^= 1 << y
        if active.bit_count() > 6:
            continue
        # Centers must be isolated in the residual complement. Isolates
        # are interchangeable when padding the active set to six vertices.
        P = active
        spare = keep ^ P
        while P.bit_count() < 6:
            b = spare & -spare
            P |= b
            spare ^= b
        def extend(path, rest):
            if not rest:
                return path
            u = path[-1]
            blocked = adj[u]
            if g is not None:
                if u == x:
                    blocked &= ~(1 << y)
                if u == y:
                    blocked &= ~(1 << x)
            for w in bits(rest & ~blocked):
                ans = extend(path + (w,), rest ^ (1 << w))
                if ans is not None:
                    return ans
        for u in bits(P):
            path = extend((u,), P ^ (1 << u))
            if path is not None:
                return keep, tuple(bits(keep ^ P)), path

for s in range(5, 17):
    for name, cycles in [('C7', [tuple(range(7))]),
                         ('C3+C4', [(0,1,2), (3,4,5,6)])]:
        c = Counter()
        for rows in cut_rows(s):
            c['cuts'] += 1
            f, edges = make_F(s, cycles, rows)
            rec = omissions(f)
            w = witness(rec, (0, 7))
            if w is None:
                continue
            c['first'] += 1
            omitted_X = 127 & ~w[0]
            assert omitted_X.bit_count() >= 2
            y = next(bits(omitted_X))
            if witness(rec, (y, 7)) is None:
                continue
            c['second'] += 1
            if witness(rec) is not None:
                continue
            c['target_free_after_two'] += 1
            cert = {g: witness(rec, g) for g in edges}
            if all(w is not None for w in cert.values()):
                c['saturated'] += 1
                print('COUNTEREXAMPLE', s, 'F edges', edges, 'witnesses', cert, flush=True)
        print(s, name, [c[k] for k in ('cuts','first','second',
                                       'target_free_after_two','saturated')], flush=True)
```
