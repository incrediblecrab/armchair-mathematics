```python
from itertools import combinations, product
from collections import Counter
import numpy as np

# Vertex 3*i+s is sheet s of type i, in order A0,A1,A2,B0,B1,B2.
Q = (
    (1,1,1,0,1,0), (1,1,1,0,0,1), (1,1,2,0,0,0),
    (1,1,1,0,1,1), (1,0,0,2,1,1), (0,1,0,2,1,1),
)
I, C, R = (0,1,2), (1,2,0), (2,0,1)
T = ((1,0,2), (2,1,0), (0,2,1))
entries = [(i,j,Q[i][j]) for i in range(6) for j in range(6) if Q[i][j]]
positions = [(i,j) for i,j,m in entries if m == 1 and i != j and not (i >= 3 > j)]
switches = ((1,1), (4,4), (5,5), (4,3), (5,3))
assert len(positions) == 12
ALL = (1 << 18) - 1
A, B = 511, ALL ^ 511

def lift(p, q, signs, t):
    perms = {(0,0):(C,), (2,2):(C,R), p:(T[0],), q:(t,)}
    for ij, sign in zip(switches, signs):
        cycle = C if sign == 1 else R
        perms[ij] = (I,cycle) if Q[ij[0]][ij[1]] == 2 else (cycle,)
    out, inc = [0]*18, [0]*18
    for i,j,m in entries:
        ps = perms.get((i,j), (I,))
        assert len(ps) == m
        for perm in ps:
            for s,h in enumerate(perm):
                u, v = 3*i+s, 3*j+h
                assert u != v and not out[u] & (1 << v)
                out[u] |= 1 << v
                inc[v] |= 1 << u
    assert [(x.bit_count(),y.bit_count()) for x,y in zip(out,inc)] == [(4,5)]*9+[(5,4)]*9
    return tuple(out), tuple(inc), (p,q,signs,t)

pc = np.fromiter((i.bit_count() for i in range(1 << 18)), dtype=np.uint8)
small = np.flatnonzero((pc >= 1) & (pc <= 7)).astype(np.uint32)

def union_table(rows):
    a = np.empty(512, dtype=np.uint32)
    a[0] = 0
    for i,r in enumerate(rows):
        n = 1 << i
        a[n:2*n] = a[:n] | np.uint32(r)
    return a

def prepare(x):
    return x, x & 511, x >> 9

def boundary(rows, ix):
    x, lo, hi = ix
    return (union_table(rows[:9])[lo] | union_table(rows[9:])[hi]) & ~x

all_small = prepare(small)
hist, by_type = Counter(), Counter()
tested = strong_pairs = 0
best, record = -1, None

for p,q in combinations(positions, 2):
    # Simultaneous sheet conjugation fixes A0->A0 to C and p to (01).
    batch = [lift(p,q,signs,t) for signs in product((1,-1), repeat=5) for t in T]
    indices = []
    for d in (0,1):
        common = np.bitwise_and.reduce(np.asarray([g[d] for g in batch], dtype=np.uint32), axis=0)
        lower = boundary(common, all_small)
        indices.append(prepare(small[pc[lower] <= 4]))

    pair_has_strong = False
    for out,inc,key in batch:
        tested += 1
        tight = []
        # A failed deletion can be extended to |S|=3, leaving both sides
        # nonempty. The smaller side then has size <=7, in one orientation.
        for rows, ix in zip((out,inc), indices):
            z = boundary(rows, ix)
            sizes = pc[z]
            if np.any(sizes < 4):
                break
            eq = sizes == 4
            tight.append((ix[0][eq].tolist(), z[eq].tolist()))
        if len(tight) != 2:
            continue

        pair_has_strong = True
        critical = set()
        for d,(xs,zs) in enumerate(tight):
            pred, tails, heads = (inc,B,A) if d == 0 else (out,A,B)
            for x,z in zip(xs,zs):
                if not x & tails:
                    continue
                b = z & heads
                while b:
                    bv = b & -b
                    b ^= bv
                    v = bv.bit_length()-1
                    incoming = pred[v] & x
                    # Delete the other three boundary vertices. The only
                    # crossing arc is critical iff v has a unique tail in x.
                    if incoming.bit_count() == 1 and incoming & tails:
                        u = incoming.bit_length()-1
                        critical.add((u,v) if d == 0 else (v,u))
        h = len(critical)
        hist[h] += 1
        by_type.update((u//3,v//3) for u,v in critical)
        if h > best:
            best, record = h, (out,inc,key,critical)
    strong_pairs += int(pair_has_strong)

assert tested == 6336
print("representatives / labeled:", tested, 6*tested)
print("strong representatives / labeled:", sum(hist.values()), 6*sum(hist.values()))
print("transposition-position pairs admitting strong lifts:", strong_pairs, "of 66")
print("critical-heavy histogram (h, representatives):", sorted(hist.items()))
print("critical incidences by (tail type,head type):", sorted(by_type.items()))
print("maximum:", best if record is not None else "no strongly 4-connected lift")

if record is not None:
    out,inc,key,critical = record
    print("first maximizer (p,q,signs,second transposition as image tuple):", key)
    print("sign order:", switches, "; +1=C, -1=C^-1")
    print("out-neighborhood bit masks:", out)

    # Independent check of the maximizer directly from vertex and arc deletion.
    def reach(rows, root, alive):
        seen = frontier = root
        while frontier:
            nxt = 0
            while frontier:
                bit = frontier & -frontier
                frontier ^= bit
                nxt |= rows[bit.bit_length()-1]
            frontier = nxt & alive & ~seen
            seen |= frontier
        return seen

    deletions = [sum(1 << i for i in s) for r in range(4)
                 for s in combinations(range(18),r)]
    checks = []
    for s in deletions:
        alive = ALL ^ s
        root = alive & -alive
        checks.append(reach(out,root,alive) == alive == reach(inc,root,alive))
    assert len(checks) == 988 and all(checks)
    print("direct deletion passes by |S|:", [sum(ok for s,ok in zip(deletions,checks)
                                                    if s.bit_count() == r) for r in range(4)])

    cuts, removable = {}, []
    for u in range(18):
        for v in range(18):
            if not out[u] & (1 << v):
                continue
            minus = list(out)
            minus[u] ^= 1 << v
            for s in deletions:
                if s & ((1 << u) | (1 << v)):
                    continue
                x = reach(minus, 1 << u, ALL ^ s)
                if x & (1 << v):
                    continue
                y = ALL ^ (x | s)
                assert sum((out[i] & y).bit_count() for i in range(18) if x & (1 << i)) == 1
                cuts[u,v] = (x,s,y)
                break
            else:
                removable.append((u,v))
    assert len(cuts) + len(removable) == 81
    assert {(u,v) for u,v in cuts if u >= 9 > v} == critical
    assert len(cuts) == 66 + best
    print("direct critical / removable:", len(cuts), len(removable))
    print("removable arcs:", removable)
    print("sole-crossing cuts (arc: (X,S,Y) bit masks):",
          cuts if best == 15 else {e:cuts[e] for e in sorted(critical)})
    if best == 15:
        print("988 deletion checks, size then lexicographic order (1=pass):",
              ''.join('1' if ok else '0' for ok in checks))
```
