```python
from collections import Counter, defaultdict
from functools import lru_cache
from itertools import combinations
import numpy as np
from scipy.sparse import csr_matrix
from scipy.sparse.csgraph import maximum_flow, breadth_first_order

def data(n, D):
    H = [sum(1 << ((x+t) % n) for x in D) for t in range(n)]
    M = {}
    for t, h in enumerate(H):
        x = h
        while True:
            M[x] = M.get(x, 0) | (1 << t)
            if not x:
                break
            x = (x-1) & h
    return H, M, Counter(M.values())

def bits(s):
    while s:
        b = s & -s
        yield b.bit_length()-1
        s ^= b

def solve(W, p, q, exceptional, min_hosts=1, require_E=False):
    L, R, E = [], [], []
    for m in sorted(W):
        if m.bit_count() < min_hosts:
            continue
        if m & (1 << p):
            L.append(m)
        elif m & (1 << q):
            R.append(m)
        elif exceptional(m):
            E.append(m)
    assert all(x & y for x in E for y in E)
    A = L + R
    k, N = len(L), len(A)
    full = (1 << N)-1
    bad = [sum(1 << j for j in range(k, N) if not (a & A[j])) for a in L]
    buckets = defaultdict(list)
    for e in E:
        buckets[sum(1 << j for j, a in enumerate(A) if a & e)].append(e)
    groups = sorted(((sum(W[e] for e in es), mask, es)
                     for mask, es in buckets.items()), reverse=True)
    suffix = [0]*(len(groups)+1)
    for i in reversed(range(len(groups))):
        suffix[i] = suffix[i+1]+groups[i][0]

    @lru_cache(None)
    def complete(live):
        left = list(bits(live & ((1 << k)-1)))
        right = [k+j for j in bits(live >> k)]
        total = sum(W[A[j]] for j in left+right)
        edges = [(i,j) for i in left for j in bits(live & bad[i])]
        if not edges:
            return total, live, 0
        src, sink = N, N+1
        r = [src]*len(left) + right + [i for i,j in edges]
        c = left + [sink]*len(right) + [j for i,j in edges]
        v = [W[A[i]] for i in left] + [W[A[j]] for j in right] + [total+1]*len(edges)
        g = csr_matrix((np.array(v, dtype=np.int64),(r,c)), shape=(N+2,N+2))
        f = maximum_flow(g, src, sink)
        res = g-f.flow
        res.eliminate_zeros()
        reach = set(breadth_first_order(res, src, directed=True, return_predecessors=False))
        pick = sum(1 << i for i in left if i in reach) | sum(1 << j for j in right if j not in reach)
        score = sum(W[A[j]] for j in bits(pick))
        assert score == total-f.flow_value
        return score, pick, int(f.flow_value)

    best, winner, details = -1, None, None
    def consider(live, eb, start):
        nonlocal best, winner, details
        score, bb, _ = complete(live)
        for j in range(start,len(groups)):
            if not (bb & ~groups[j][1]):
                eb |= 1 << j
        if require_E and not eb:
            return
        ew = sum(groups[j][0] for j in bits(eb))
        if ew+score > best:
            best = ew+score
            final_live = full
            for j in bits(eb):
                final_live &= groups[j][1]
            bs, bp, cut = complete(final_live)
            assert bs == score
            winner = [A[j] for j in bits(bp)] + [e for j in bits(eb) for e in groups[j][2]]
            details = (ew, bs+cut, cut)

    for j,(w,a,es) in enumerate(groups):
        consider(a, 1 << j, 0)
    nodes = 0
    def visit(i, live, eb, ew):
        nonlocal nodes
        nodes += 1
        score = complete(live)[0]
        if ew+score+suffix[i] <= best:
            return
        consider(live, eb, i)
        if i == len(groups) or ew+score+suffix[i] <= best:
            return
        w,a,_ = groups[i]
        visit(i+1, live & a, eb | (1 << i), ew+w)
        if live & ~a:
            visit(i+1, live, eb, ew)
    visit(0, full, 0, 0)
    assert winner is not None and sum(W[m] for m in winner) == best
    assert all(a & b for a in winner for b in winner)
    print("min_hosts", min_hosts, "require_E", require_E,
          "parts", [sum(W[m] for m in P) for P in (L,R,E)],
          "opt", best, "(selected E, surviving base, matching)", details,
          "nodes", nodes, flush=True)
    return best, winner

D29 = {0,1,2,3,8,9,10,16,17,24}
_, M29, W29 = data(29,D29)
print("29: same three cubes, removing all single-witness omissions")
solve(W29, 0, 1, lambda m: bool(m & (1 << 8)), min_hosts=2)

A7 = {0,1,3}
D35 = {x for x in range(35) if x%5 == 0 or (x%5 == 1 and x%7 in A7)
       or (x%5 == 2 and (-x)%7 in A7)}
H, M, W = data(35,D35)
hist = Counter()
for m,w in W.items():
    if m & 1:
        hist[m.bit_count()] += w
print("35: witness-count histogram in one base cube", sorted(hist.items()))

@lru_cache(None)
def shared(T):
    h = (1 << 35)-1
    for t in T:
        h &= H[t]
    return 1 << h.bit_count()

def majority_size(T):
    return (sum(shared(s) for s in combinations(T,3))
            -3*sum(shared(s) for s in combinations(T,4)) + 6*shared(T))

peak, peakT = max((majority_size((0,)+s),(0,)+s)
                  for s in combinations(range(1,35),4))
tm = sum(1 << t for t in peakT)
assert peak == sum(w for m,w in W.items() if (m & tm).bit_count() >= 3)
h2 = sum(v for j,v in hist.items() if j >= 2)
print("35: largest majority pool over ALL five distinct shifts", peak, "example", peakT,
      "uniform upper bound with no single-witness words", 2*h2+peak, flush=True)

T = (0,5,1,6,11)
tm = sum(1 << t for t in T)
exc = lambda m: (m & tm).bit_count() >= 3
print("35: nondegenerate five hosts", T, "majority pool before assignment", majority_size(tuple(sorted(T))))
assert any(exc(m) and not m & 33 for m in W)
solve(W,0,5,exc)
# An exception outside both bases is incompatible with every one-witness base word.
v, win = solve(W,0,5,exc,min_hosts=2,require_E=True)
if v >= 8193:
    keep = set(win)
    maximal = []
    for x in sorted((x for x,m in M.items() if m in keep), key=int.bit_count, reverse=True):
        if not any(x & ~y == 0 for y in maximal):
            maximal.append(x)
    print("WIN: n=35; D=", sorted(D35), "maximal omissions as integer bitsets", maximal)
```
