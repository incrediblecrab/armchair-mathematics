```python
from functools import lru_cache
from itertools import combinations
import numpy as np

def core(sizes, rows):
    cuts = np.cumsum([0] + sizes)
    blocks = [slice(a, b) for a, b in zip(cuts, cuts[1:])]
    m = np.zeros((cuts[-1], cuts[-1]), dtype=bool)
    for i, j in combinations(range(len(sizes)), 2):
        m[blocks[i], blocks[j]] = True
    prod = np.eye(sizes[0], dtype=bool)
    for i, masks in enumerate(rows):
        rel = np.array([[(v >> j) & 1 for j in range(sizes[i+1])]
                        for v in masks], dtype=bool)
        m[blocks[i], blocks[i+1]] = rel
        prod = prod @ rel
    m[blocks[0], blocks[-1]] = ~prod
    return m | m.T

A = core([7,5,7], [[0,31,31,0,31,0,31], [85]*5])
B = core([5]*4, [[16,31,16,31,31], [30,30,24,26,0], [31,13,13,13,13]])
assert (A.sum()//2, B.sum()//2) == (73,113)
M = np.full((40,40), -1, dtype=np.int16)
M[:19,:19] = np.where(A, 0, -1)
M[19:39,19:39] = np.where(B, 0, -1)
M[:19,19:39] = np.arange(1,381).reshape(19,20)
M[19:39,:19] = M[:19,19:39].T
M[39,:39] = M[:39,39] = np.arange(381,420)
code = M.tolist()

def layout(h, gap=None):
    a = 0
    order = []
    for j in range(20):
        if j != h:
            order.append(a)
            a += 1
        order.append(19+j)
    if gap is not None:
        order.insert(gap, 39)
    return order

Q = {n: np.array(list(combinations(range(n),5)), dtype=np.int16)
     for n in (39,40)}

def edgecodes(kind, w):
    dest = w[1:] if kind == 'P' else w[1:]+w[:1]
    return [code[a][b] for a,b in zip(w,dest)]

def propagate(order, common=False):
    n = len(order)
    rank = {v: (v if v < 19 else v-19) if common else i
            for i,v in enumerate(order)}
    q = np.array(order, dtype=np.int16)[Q[n]]
    if common:
        slots = np.where(q < 19, q, q-19)
        q = q[(np.diff(slots, axis=1) > 0).all(axis=1)]
    p = M[q, np.roll(q, -1, axis=1)]
    keep = (p >= 0).all(axis=1)
    q, p = q[keep], p[keep]
    state = np.zeros(420, dtype=np.int8)
    state[0] = 1
    why = {}
    rounds = 0

    def extract(last):
        trace = []
        seen = set()
        def visit(step):
            kind, target, w = step
            for e in edgecodes(kind, w):
                if e > 0 and e != target and e not in seen:
                    visit(why[e])
                    seen.add(e)
            trace.append(step)
        visit(last)
        return trace

    while True:
        rounds += 1
        old = len(why)
        red = {u: [v for v in order if u != v and
                   (code[u][v] == -1 or state[code[u][v]] == -1)]
               for u in order}

        # For a proposed step u -> v, join its longest fixed-red
        # exterior prefix (ending at u) and interior suffix (starting at v).
        @lru_cache(None)
        def head(u,v):
            ru, rv = rank[u], rank[v]
            return max((head(w,u)+(u,) for w in red[u]
                        if (ru < rv < rank[w] or rank[w] < rv < ru)),
                       key=len, default=(u,))

        @lru_cache(None)
        def tail(u,v):
            lo, hi = sorted((rank[u],rank[v]))
            return max(((v,)+tail(v,k) for k in red[v] if lo < rank[k] < hi),
                       key=len, default=(v,))

        for u,v in combinations(order, 2):
            x = code[u][v]
            if rank[u] == rank[v] or x == 0 or (x > 0 and state[x] == 1):
                continue
            for a,b in ((u,v),(v,u)):
                pre, post = head(a,b), tail(a,b)
                if len(pre)+len(post) < 10:
                    continue
                start = max(0,len(pre)-9)
                w = (pre+post)[start:start+10]
                if x < 0 or state[x] == -1:
                    return extract(('P',None,w)), rounds, len(why)
                why[x] = ('P',x,w)
                state[x] = 1
                break

        s = state[p]
        bad = np.flatnonzero((s == 1).all(axis=1))
        if len(bad):
            # Prefer a contradiction with fewer free perimeter edges.
            i = bad[np.argmin((p[bad] > 0).sum(axis=1))]
            return extract(('C',None,tuple(q[i].tolist()))), rounds, len(why)
        units = np.flatnonzero((s >= 0).all(axis=1) & ((s == 0).sum(axis=1) == 1))
        if len(units):
            xs = p[units][s[units] == 0]
            uniq, first = np.unique(xs, return_index=True)
            for x,i in zip(uniq.tolist(), units[first]):
                why[x] = ('C',x,tuple(q[i].tolist()))
                state[x] = -1
        if len(why) == old:
            return None, rounds, len(why)

# Independently replay each inference against the ordered graph definitions.
def checks(trace, order):
    pos = {v:i for i,v in enumerate(order)}
    known = {-1:-1, 0:1}
    for kind,x,w in trace:
        if any(v not in pos for v in w) or len(set(w)) != len(w):
            return False
        t = sorted(w, key=pos.get)
        if kind == 'P':
            def alt(t):
                return tuple(t[i//2] if i%2 == 0 else t[-1-i//2] for i in range(10))
            if len(t) != 10 or w not in (alt(t),alt(t[::-1])):
                return False
            color = -1
        else:
            if len(t) != 5:
                return False
            if set(edgecodes_positions(w)) != set(edgecodes_positions(t)):
                return False
            color = 1
        edges = edgecodes(kind,w)
        if any(known.get(e) != color for e in edges if e != x):
            return False
        if x is None:
            return True
        if x in known or x not in edges:
            return False
        known[x] = -color
    return False

def edgecodes_positions(w):
    return [tuple(sorted((a,b))) for a,b in zip(w,w[1:]+w[:1])]

orders = {(h,g):layout(h,g) for h in range(20) for g in range(40)}
covered = set()
def record(trace, label):
    new = {k for k,o in orders.items() if k not in covered and checks(trace,o)}
    assert new
    covered.update(new)
    print("proof",label,"steps",len(trace),"new (h,gap) exclusions",len(new),
          "all-gap h so far",[h for h in range(20) if all((h,g) in covered for g in range(40))],
          flush=True)
    if len(trace) <= 16:
        for step in trace:
            print(" ",step)
    return new

# Strict slot comparisons hold in every layout, including after any insertion.
trace,r,f = propagate(layout(19),common=True)
print("shared strict-slot test: rounds",r,"forced",f,"contradiction",trace is not None)
if trace is not None:
    assert checks(trace,layout(19))
    record(trace,"shared")

for gap in (19,0,39):
    for h in range(20):
        if (h,gap) in covered:
            continue
        trace,r,f = propagate(orders[h,gap])
        if trace is None:
            print("needs SAT after propagation:",h,gap,"rounds",r,"forced",f,flush=True)
        else:
            assert checks(trace,orders[h,gap])
            record(trace,(h,gap))
print("certified placements out of 800:",len(covered))
print("remaining requested placements:",[(h,g) for g in (19,0,39) for h in range(20)
                                        if (h,g) not in covered])
```
