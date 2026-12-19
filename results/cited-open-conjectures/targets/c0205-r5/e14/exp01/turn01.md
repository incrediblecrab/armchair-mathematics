```python
from collections import Counter, defaultdict
from functools import lru_cache
from itertools import combinations
from time import monotonic

import networkx as nx
import numpy as np
from pysat.card import CardEnc, EncType
from pysat.solvers import Minisat22

start = monotonic()
V = 4095
X = 63
Y = V ^ X
bits = [tuple(i for i in range(12) if m >> i & 1) for m in range(4096)]
pc = np.array([len(b) for b in bits], dtype=np.int16)
seps = [(1 << i) | (1 << j) for i, j in combinations(range(12), 2)]

# A colored tree is encoded by its least rooted, recursively sorted code.
types = set()
for n in range(1, 13):
    trees = [nx.empty_graph(1)] if n == 1 else nx.nonisomorphic_trees(n)
    for t in trees:
        col = nx.single_source_shortest_path_length(t, 0)
        for flip in range(2):
            def rooted(i, parent):
                return ((col[i] ^ flip) & 1,
                        tuple(sorted(rooted(j, i) for j in t[i] if j != parent)))
            types.add(min(rooted(i, -1) for i in t))

def flatten(t):
    nodes, edges = [], []
    def visit(r, parent):
        i = len(nodes)
        nodes.append(r[0])
        if parent >= 0:
            edges.append((parent, i))
        for child in r[1]:
            visit(child, i)
    visit(t, -1)
    return nodes, edges

comp = []
for t in sorted(types):
    nodes, edges = flatten(t)
    a, b = nodes.count(0), nodes.count(1)
    if a <= 6 and b <= 6:
        comp.append((a, b, nodes, edges))
by_size = defaultdict(list)
for i, (a, b, _, _) in enumerate(comp):
    by_size[a, b].append(i)

def multisets(a, b, left, lo=0):
    if left == 1:
        for i in by_size[a, b]:
            if i >= lo:
                yield (i,)
        return
    for i in range(lo, len(comp)):
        x, y = comp[i][:2]
        if x <= a and y <= b and a+b-x-y >= left-1:
            for tail in multisets(a-x, b-y, left-1, i):
                yield (i,) + tail

def heavy(parts):
    nxt, rows = [0, 6], [0]*6
    for idx in parts:
        _, _, colors, edges = comp[idx]
        labels = []
        for c in colors:
            labels.append(nxt[c])
            nxt[c] += 1
        for i, j in edges:
            x, y = sorted((labels[i], labels[j]))
            rows[y-6] |= 1 << x
    assert nxt == [6, 12]
    return tuple(rows)

forests = {h: sorted(heavy(p) for p in multisets(6, 6, 12-h))
           for h in (9, 10, 11)}
for h, fs in forests.items():
    assert len(set(fs)) == len(fs)
    assert all(sum(m.bit_count() for m in r) == h for r in fs)
print("Part-preserving forest counts:", {h: len(fs) for h, fs in forests.items()},
      flush=True)

arcs = [(i,j) for i in range(12) for j in range(12)
        if i != j and not (i >= 6 > j)]
var = {e:k for k,e in enumerate(arcs,1)}
assert len(var) == 96

# Every ordered cut with separator size two. For private heavy cuts both
# shores must have size >=2 (the tail has four exits, the head four entries).
P, Q = [], []
for s in seps:
    alive = V ^ s
    p = (alive-1) & alive
    while p:
        q = alive ^ p
        if p.bit_count() >= 2 and q.bit_count() >= 2:
            P.append(p)
            Q.append(q)
        p = (p-1) & alive
P, Q = np.array(P, dtype=np.int32), np.array(Q, dtype=np.int32)
px, py, qx, qy = P & X, P >> 6, Q & X, Q >> 6
xkey, ykey, hkey = px*64+qx, qy*64+py, py*64+qx
cross = [tuple(var[i,j] for i in bits[p] for j in bits[q] if (i,j) in var)
         for p,q in zip(P,Q)]
a, b = np.arange(4096)//64, np.arange(4096)%64
six = np.arange(64)

@lru_cache(maxsize=256)
def side(deg, forward):
    # A=PX, B=QX; on Y reverse all arcs and exchange shores.
    # c[j] is the exact internal indegree. A cannot send to B.
    inside_cap = np.zeros(4096, dtype=np.int16)
    need_b = np.zeros_like(inside_cap)
    supply_b = np.zeros_like(inside_cap)
    ok = (a & b) == 0
    for j,d in enumerate(deg):
        aj, bj = (a >> j) & 1, (b >> j) & 1
        c = 4-d
        ok &= (bj == 0) | (c <= 5-pc[a])
        inside_cap += (1-bj)*np.minimum(c, pc[a]-aj)
        need_b += bj*c
        supply_b += (1-aj)*np.minimum(3, pc[b]-bj)
    lower = np.maximum(3*pc[a]-inside_cap, pc[a]*np.maximum(0,pc[b]-2))
    # Three disjoint forward arcs are necessary: deleting a two-vertex
    # cover of the forward arcs would disconnect X from Y.
    ok &= (need_b <= supply_b) & (lower <= forward-np.maximum(0,3-pc[a]))
    return ok, lower

def candidates(H, hd, td, f):
    okx, lx = side(hd, f)
    oky, ly = side(td, f)
    ok = okx[xkey] & oky[ykey] & (lx[xkey]+ly[ykey] <= f)
    if f == 3:
        # A path from PX to QY avoiding S must use the private backward
        # arc, hence two forward arcs. The two other disjoint paths
        # would each need a further forward arc.
        ok &= (px == 0) | (qy == 0)
    tab = np.zeros((64,64), dtype=np.int64)
    for m in range(1,64):
        l = m & -m
        i = l.bit_length()-1
        tab[m] = tab[m-l] | ((six & H[i]).astype(np.int64) << (6*i))
    z = tab.ravel()[hkey]
    ix = np.flatnonzero(ok & (z != 0) & ((z & (z-1)) == 0))
    labels = z[ix]
    return sorted((ix[labels == 1 << (6*i+j)]
                   for i in range(6) for j in bits[H[i]]), key=len)

def reach(rows, src, alive):
    r = 1 << src
    while True:
        t = r
        for i in bits[r]:
            t |= rows[i] & alive
        if t == r:
            return r
        r = t

def transpose(rows):
    return [sum(1 << i for i in range(12) if rows[i] >> j & 1)
            for j in range(12)]

def failures(rows, separators):
    rev = transpose(rows)
    for s in separators:
        alive = V ^ s
        src = bits[alive][0]
        r = reach(rows, src, alive)
        if r != alive:
            yield r, alive ^ r
        else:
            r = reach(rev, src, alive)
            if r != alive:
                yield alive ^ r, r

def certify(rows):
    dels = [0] + [1 << i for i in range(12)] + seps
    assert len(dels) == 79 and not list(failures(rows,dels))
    assert [(transpose(rows)[i].bit_count(), rows[i].bit_count()) for i in range(12)] == [(4,3)]*6+[(3,4)]*6
    cert = []
    for u in range(12):
        for v in bits[rows[u]]:
            d = rows.copy()
            d[u] ^= 1 << v
            for s in seps:
                if s & ((1 << u) | (1 << v)):
                    continue
                p = reach(d,u,V^s)
                if not (p >> v & 1):
                    q = V ^ s ^ p
                    assert [(i,j) for i in bits[p] for j in bits[rows[i]&q]] == [(u,v)]
                    cert.append((u,v,p,s,q))
                    break
    return cert

def test(H):
    td = tuple(m.bit_count() for m in H)
    hd = tuple(sum(m >> j & 1 for m in H) for j in range(6))
    f = sum(td)-6
    if max(hd+td) > 4:
        return "degree"
    if any(not any((H[i] & ~s & X) for i in range(6) if not s >> (6+i) & 1)
           for s in seps):
        return "reverse-cover"
    opts = candidates(H, hd, td, f)
    if not len(opts[0]):
        return "no-single-cut"
    cnf, top = [], len(var)
    def exact(lits, k):
        nonlocal top
        enc = CardEnc.equals(lits, bound=k, top_id=top, encoding=EncType.seqcounter)
        top = max(top,enc.nv)
        cnf.extend(enc.clauses)
    for i in range(12):
        exact([v for (u,_),v in var.items() if u == i], 3 if i < 6 else 4-td[i-6])
        exact([v for (_,w),v in var.items() if w == i], 4-hd[i] if i < 6 else 3)
    for s in seps:
        cnf.append([var[i,j] for i in bits[X & ~s] for j in bits[Y & ~s]])
    with Minisat22(bootstrap_with=cnf) as sat:
        def solve():
            sat.conf_budget(20000)
            return sat.solve_limited()
        for k, cut_ids in enumerate(opts,1):
            selectors = list(range(top+1,top+1+len(cut_ids)))
            top += len(cut_ids)
            sat.add_clause(selectors)
            sat.append_formula(([-z,-v] for z,ci in zip(selectors,cut_ids) for v in cross[ci]))
            if k < 2:
                continue
            ans = solve()
            if ans is False:
                return "UNSAT"
            if ans is None:
                return "budget"
        # Separate the zero-heavy-crossing strength clauses lazily.
        while True:
            pos = {v for v in sat.get_model() if 0 < v <= len(var)}
            rows = [0]*6 + list(H)
            for (i,j),v in var.items():
                if v in pos:
                    rows[i] |= 1 << j
            bad = list(failures(rows,seps))
            if not bad:
                cert = certify(rows)
                assert len(cert) == 42
                print("SOLUTION rows:", rows, "79/79; (u,v,P,S,Q) masks:", cert, flush=True)
                return "SAT"
            for p,q in bad:
                sat.add_clause([var[i,j] for i in bits[p] for j in bits[q] if (i,j) in var])
            ans = solve()
            if ans is not True:
                return "UNSAT" if ans is False else "budget"

control = [100,152,289,530,38,25,1285,2570,1105,2210,2372,1672]
assert len(certify(control)) == 34
stats, pending = {h:Counter() for h in forests}, []
def run(first=0, seconds=250):
    deadline = start+seconds if first == 0 else monotonic()+seconds
    jobs = [(h,i,H) for h,fs in forests.items() for i,H in enumerate(fs)]
    for n in range(first,len(jobs)):
        if monotonic() >= deadline:
            print("NEXT global index", n, "of", len(jobs))
            break
        h,i,H = jobs[n]
        r = test(H)
        stats[h][r] += 1
        if r == "budget":
            pending.append(n)
        if r == "SAT":
            print("forest",h,i,H)
            break
        if (n+1)%100 == 0:
            print("processed through", n, "elapsed", round(monotonic()-start,1), flush=True)
    else:
        print("Reached end of forest list.")
    print("Disposition by h:", stats, "budget-limited global indices:", pending, flush=True)

run()
```
