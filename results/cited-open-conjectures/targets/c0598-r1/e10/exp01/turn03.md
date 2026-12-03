```python
from collections import deque
from itertools import combinations, islice, product
from pysat.solvers import Minisat22

def edge(u, v):
    return (u, v) if u < v else (v, u)

def seed(labels, offset):
    p, e = labels[:7], labels[7:]
    t = {edge(u, v): -1 for u, v in combinations(labels, 2)}
    for u, v in [*zip(p, p[1:]), *zip(p, e), *((p[6], x) for x in e)]:
        t[edge(u, v)] = 0
    for j, (u, v) in enumerate(combinations(e, 2), 1):
        t[edge(u, v)] = offset+j
    return t

def adj(n, edges):
    a = [0]*n
    for u, v in edges:
        a[u] |= 1 << v
        a[v] |= 1 << u
    return a

def paths8(a):
    def grow(p, room):
        v = p[-1]
        cand = a[v] & room
        if len(p) == 7:
            while cand:
                b = cand & -cand
                cand ^= b
                if b.bit_length()-1 > p[0]:
                    yield p + (b.bit_length()-1,)
            return
        room &= ~(a[v] | (1 << v))
        while cand:
            b = cand & -cand
            cand ^= b
            yield from grow(p + (b.bit_length()-1,), room)
    for v in range(len(a)):
        yield from grow((v,), ((1 << len(a))-1) ^ (1 << v))

def lits(m, offset):
    return [(offset+i+1) * (1 if m >> i & 1 else -1) for i in range(10)]

old = seed(tuple(range(12)), 0)
def single(m):
    return adj(12, (p for p, t in old.items() if t == 0 or t > 0 and m >> (t-1) & 1))

live = [m for m in range(1024) if next(paths8(single(m)), None) is None]
assert len(live) == 244

class Union:
    def __init__(self, reuse):
        self.reuse = reuse
        self.n = 17-int(reuse)
        exits = (0,12,13,14,15) if reuse else (12,13,14,15,16)
        new = seed(tuple(range(1,8))+exits, 10)
        assert all(old[p] == new[p] for p in old.keys() & new.keys())
        self.t = old | new
        cross = [p for p in combinations(range(self.n), 2) if p not in self.t]
        self.t.update({p: j for j, p in enumerate(cross, 21)})
        self.s = Minisat22()
        q = 20 + len(cross)
        self.s.add_clause([q, -q])

    def find(self, m, n):
        assumptions = (lits(m,0) if m is not None else []) + (lits(n,10) if n is not None else [])
        while self.s.solve(assumptions=assumptions):
            pos = {v for v in self.s.get_model() if v > 0}
            a = adj(self.n, (p for p,t in self.t.items() if t == 0 or t in pos))
            pp = list(islice(paths8(a), 64))
            if not pp:
                masks = tuple(sum(1 << i for i in range(10) if off+i+1 in pos)
                              for off in (0,10))
                assert (m is None or m == masks[0]) and (n is None or n == masks[1])
                return (*masks, self.reuse, tuple(p for p,t in self.t.items() if t > 20 and t in pos))
            for path in pp:
                clause = []
                for i,j in combinations(range(8),2):
                    t = self.t[edge(path[i], path[j])]
                    if t > 0:
                        clause.append(-t if j == i+1 else t)
                self.s.add_clause(clause)
        return None

systems = (Union(True), Union(False))
def arc(m, n):
    for s in systems:
        w = s.find(m, n)
        if w is not None:
            return w
    return None

exception, = [m for m in live if arc(m, m) is None]
print("exceptional mask without self-loop", exception, flush=True)
pred, succ = arc(None, exception), arc(exception, None)
print("example incoming / outgoing arcs", pred, succ, flush=True)
if pred is not None:
    # Shortest cycle through the exception; successors already discovered
    # never need testing a second time from the same or a later BFS layer.
    queue, parent = deque([exception]), {exception: None}
    while queue:
        v = queue.popleft()
        if v != exception and (back := arc(v, exception)) is not None:
            route = [back]
            while v != exception:
                w = parent[v]
                route.append(w)
                v = w[0]
            print("shortest cycle through exception (source,target,reuse,cross)", route[::-1])
            break
        for n in live:
            if n not in parent and (w := arc(v,n)) is not None:
                parent[n] = w
                queue.append(n)
    else:
        print("no cycle through exception; reachable masks", len(parent))

# Prioritize the mask-0 loop: check all six required states for a cop
# move having no safe reply even in an arbitrary induced-P8-free extension.
a = single(0)
closed = [v | (1 << i) for i,v in enumerate(a)]
types = []
for m in range(4096):
    extended = [v | (((m >> i) & 1) << 12) for i,v in enumerate(a)] + [m]
    if next(paths8(extended), None) is None:
        types.append(m)
print("mask 0: number of P8-free single-vertex types", len(types))
K = tuple(range(5))
states = [(K,6)] + [(tuple(sorted(set(K)-{i}|{5})), 7+i) for i in K]
def moves(C, closed):
    return {tuple(sorted(vs)) for vs in product(*[
        [u for u in range(len(closed)) if closed[c] >> u & 1] for c in C])}
for C,r in states:
    best = None
    blocked = 0
    for D in moves(C,closed):
        cover = d = 0
        for v in D:
            cover |= closed[v]
            d |= 1 << v
        if closed[r] & ~cover:
            continue
        fresh = sum(1 for m in types if (m >> r & 1) and not (m & d))
        blocked += fresh == 0
        if best is None or (fresh,D) < best:
            best = (fresh,D)
    print("required state", C,r, "moves with no possible reply", blocked,
          "minimum (fresh types, cop destination) when no old reply", best)

# Exact game number of the explicit 33-edge mask-0 loop from turn 1.
s = systems[0]
extra = {(8,12),(8,13),(8,14),(8,15),(9,13),(9,14),(9,15),(10,15),(11,15)}
a = adj(16, [p for p,t in s.t.items() if t == 0] + sorted(extra))
assert sum(v.bit_count() for v in a) == 66 and next(paths8(a),None) is None
closed = [v | (1 << i) for i,v in enumerate(a)]
from itertools import combinations_with_replacement
for k in (1,2,3,4):
    rows = list(combinations_with_replacement(range(16), k))
    index = {C:i for i,C in enumerate(rows)}
    A = []
    for C in rows:
        cover = 0
        for v in C:
            cover |= closed[v]
        A.append(65535 ^ cover)
    counts = [sum(x.bit_count() for x in A)]
    if all(A):
        dest = [[index[D] for D in moves(C,closed)] for C in rows]
        while True:
            reach = []
            for x in A:
                y = 0
                while x:
                    b = x & -x
                    x ^= b
                    y |= closed[b.bit_length()-1]
                reach.append(y)
            B = A.copy()
            for i,ds in enumerate(dest):
                for j in ds:
                    B[i] &= reach[j]
                    if not B[i]:
                        break
            if B == A:
                break
            A = B
            counts.append(sum(x.bit_count() for x in A))
            if not any(A):
                break
    print("witness game:", k, "cops, safe-state counts", counts,
          "remaining nonempty rows", sum(bool(x) for x in A), "/", len(rows))
    if not all(A):
        print("exact cop number", k)
        break
```
