```python
from itertools import combinations, permutations, product
from collections import Counter
import numpy as np
from scipy.optimize import linear_sum_assignment

def bits(mask):
    while mask:
        b = mask & -mask
        yield b.bit_length() - 1
        mask ^= b

def reach(rows, u, live, skip=None):
    seen = todo = 1 << u
    while todo:
        b = todo & -todo
        todo ^= b
        i = b.bit_length() - 1
        step = rows[i]
        if skip is not None and i == skip[0]:
            step &= ~(1 << skip[1])
        new = step & live & ~seen
        todo |= new
        seen |= new
    return seen

def deletion_masks(n, size):
    for s in combinations(range(n), size):
        yield sum(1 << i for i in s)

def transpose(rows):
    return [sum(1 << i for i, row in enumerate(rows) if row >> j & 1)
            for j in range(len(rows))]

def rectangle_data(rows, k):
    n = len(rows)
    full = (1 << n) - 1
    assert n > k and all(not (row >> i & 1) for i, row in enumerate(rows))
    cols = transpose(rows)
    matrix = [row | (1 << i) for i, row in enumerate(rows)]
    entries = {(i, j) for i, row in enumerate(matrix) for j in bits(row)}
    private = {}
    checks = 0

    # Off-diagonal private rectangles are disjoint in identity labels.
    for size in range(k):
        for s in deletion_masks(n, size):
            live = full ^ s
            root = next(bits(live))
            assert reach(rows, root, live) == reach(cols, root, live) == live
            checks += 1
            if size != k - 1:
                continue
            for i in bits(live):
                for j in bits(rows[i] & live):
                    e = (i, j)
                    if e in private:
                        continue
                    x = reach(rows, i, live, e)
                    if not (x >> j & 1):
                        private[e] = (x, live ^ x)

    # For a diagonal private rectangle X cap Y = {i}; exactly k labels
    # are outside X union Y. In their absence i has no positive-length
    # return path: its forward reachable set contains no in-neighbor of i.
    unresolved = set(range(n))
    for s in deletion_masks(n, k):
        if not unresolved:
            break
        live = full ^ s
        for i in tuple(unresolved):
            if live >> i & 1:
                x = reach(rows, i, live)
                if not (x & cols[i]):
                    private[i, i] = (x, (live ^ x) | (1 << i))
                    unresolved.remove(i)

    for (i, j), (x, y) in private.items():
        assert x >> i & 1 and y >> j & 1
        assert x.bit_count() + y.bit_count() == n - k + 1
        assert sum((matrix[a] & y).bit_count() for a in bits(x)) == 1
    return matrix, entries, private, checks

def analyze(rows, k):
    n = len(rows)
    b, entries, private, checks = rectangle_data(rows, k)
    forced = entries - private.keys()
    tight_r = [v.bit_count() == k + 1 for v in b]
    tight_c = [v.bit_count() == k + 1 for v in transpose(b)]
    joint = {(i,j) for i,j in entries if tight_r[i] and tight_c[j]}
    # Minimize missed forced entries first, then joint pairs. An optimum
    # missing zero forced entries extends them all, even if they conflict
    # in other instances. A second optimum reverses the two priorities.
    def optimum(force_first):
        W = n + 1
        cost = np.full((n,n), (n+1)**3, dtype=np.int64)
        for e in entries:
            a, z = int(e not in forced), int(e in joint)
            cost[e] = W*a + z if force_first else a + W*z
        ri, cj = linear_sum_assignment(cost)
        m = dict(zip(map(int,ri), map(int,cj)))
        matched = set(m.items())
        assert matched <= entries
        return len(forced - matched), len(matched & joint), m

    missed, joints, m = optimum(True)
    missed2, joints2, _ = optimum(False)
    collision = (len({i for i,j in forced}) < len(forced)
                 or len({j for i,j in forced}) < len(forced))
    if missed == joints == 0:
        inv = {j:i for i,j in m.items()}
        arcs = sorted((i,inv[j]) for i,j in entries - set(m.items()))
        d = [0]*n
        for i,j in arcs:
            d[i] |= 1 << j
        dt = transpose(d)
        pairs = [(dt[i].bit_count(),d[i].bit_count()) for i in range(n)]
        assert all(pair != (k,k) for pair in pairs)
        passed = 0
        for size in range(k):
            for s in deletion_masks(n,size):
                live = ((1<<n)-1) ^ s
                root = next(bits(live))
                assert reach(d,root,live) == reach(dt,root,live) == live
                passed += 1
        blockers = {}
        for i,v in arcs:
            x,y = private[i,m[v]]
            y = sum(1 << inv[j] for j in bits(y))
            assert not x & y
            s = ((1<<n)-1) ^ (x | y)
            assert s.bit_count() == k-1
            assert not (reach(d,i,x|y,(i,v)) >> v & 1)
            blockers[i,v] = list(bits(s))
        print("HIT", "k",k,"matrix",b,"matching",m,"arcs",arcs,
              "degrees(in,out)",pairs,"deletion_checks",passed,"blockers",blockers)
    return (checks, len(entries), len(forced), sum(i != j for i,j in forced),
            collision, missed, joints, missed2, joints2)

def ring(local, seams, trim=False):
    a = len(local)
    d = []
    for t,perm in enumerate(seams):
        for i,row in enumerate(local):
            if trim and i in (3,4,5):
                row &= ~(1 << {3:1,4:0,5:2}[i])
            mask = row << (a*t)
            if i in (3,4,5):
                mask |= 1 << (a*((t+1)%len(seams)) + perm[i-3])
            d.append(mask)
    return d

print("key=(intact deletion checks, ones, forced, forced off original diagonal,"
      " forced collision, min missed forced, joints at that optimum,"
      " missed forced at min joints, min joints)")
p = (0,1,2)
print("8-local x3:", analyze(ring([14,81,67,176,200,152,38,37], [p]*3),3))
ps = list(permutations(p))
for trim in (False,True):
    hist = Counter(analyze(ring([38,21,11,50,41,28],seams,trim),3)
                   for seams in product(ps,repeat=2))
    print("6-local x2, trim =",trim, "histogram:", sorted(hist.items()))
```
