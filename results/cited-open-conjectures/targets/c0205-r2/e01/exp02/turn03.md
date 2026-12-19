```python
from collections import Counter
from itertools import combinations, permutations
import numpy as np

def partitions(k):
    # Relabel high vertices independently on the two sides by first occurrence.
    words = [()]
    for _ in range(k):
        words = [w + (x,) for w in words for x in range(max(w, default=-1) + 2)]
    return words

def trees(leftword, rightword, m):
    dl = [1 + leftword.count(i) for i in range(m)]
    dr = [1 + rightword.count(j) for j in range(m)]
    a = b = 0
    rows = [0] * m
    for _ in range(2*m - 2):
        if 1 in dl:
            i = dl.index(1)
            j = rightword[b]
            b += 1
        else:
            j = dr.index(1)
            i = leftword[a]
            a += 1
        rows[i] |= 1 << j
        dl[i] -= 1
        dr[j] -= 1
    assert a == b == m-1
    rows[dl.index(1)] |= 1 << dr.index(1)
    return rows

def candidates(k):
    # n=2k+2. In an avoiding perfect matching, Mader's two low-vertex
    # bounds force exactly m=k+1 low vertices per side. The high-high
    # graph avoids the matching and hence is a forest with h<=2m-1.
    # Expansion of the low rows and its transpose give q>=m-1 low-low
    # edges; degree sums give h>=m+q. Thus q=m-1, a matching, and the
    # high-high graph is a tree. Every high vertex has degree m+1.
    m = k+1
    full = (1 << m)-1
    P = partitions(k)
    perms = {p: sorted(set(permutations(p))) for p in P}
    for a in P:
        lowrows = [((full ^ (1 << x)) << m) | (1 << i) for i,x in enumerate(a)]
        lowrows.append(full << m)
        for b in P:
            highbase = [full ^ sum(1 << j for j,x in enumerate(b) if x == i)
                        for i in range(m)]
            for leftword in perms[b]:
                for rightword in perms[a]:
                    t = trees(leftword, rightword, m)
                    yield lowrows + [(v << m) | u for v,u in zip(t, highbase)]

def direct(rows, k):
    n = len(rows)
    high = [sum((r >> j) & 1 for r in rows) > k+1 for j in range(n)]
    owner = [-1]*n
    def augment(i, seen):
        for j in range(n):
            if (rows[i] >> j) & 1 and (rows[i].bit_count() > k+1 or high[j]) and j not in seen:
                seen.add(j)
                if owner[j] < 0 or augment(owner[j], seen):
                    owner[j] = i
                    return True
        return False
    assert all(augment(i, set()) for i in range(n))
    D = [sum(1 << v for j,v in enumerate(owner) if v != i and (r >> j) & 1)
         for i,r in enumerate(rows)]
    pairs = [(r.bit_count(), sum((q >> i) & 1 for q in D)) for i,r in enumerate(D)]
    assert (k,k) not in pairs
    full = (1 << n)-1
    cuts = [sum(1 << i for i in s) for t in range(k) for s in combinations(range(n),t)]
    def reach(i,S):
        R = 1 << i
        while True:
            W = R
            for v,r in enumerate(D):
                if (R >> v) & 1:
                    W |= r & ~S
            if W == R:
                return R
            R = W
    for S in cuts:
        assert all(reach(i,S) == full ^ S for i in range(n) if not (S >> i) & 1)
    cert = []
    for i,r in enumerate(D):
        for j in range(n):
            if (r >> j) & 1:
                D[i] ^= 1 << j
                S = next(S for S in cuts if not S & ((1 << i) | (1 << j))
                         and not (reach(i,S) >> j) & 1)
                cert.append((i,j,S))
                D[i] = r
    print("CERTIFIED k,G rows,right-to-left matching,D rows,(out,in),cut count,arc witnesses:",
          k, rows, owner, D, pairs, len(cuts), cert, flush=True)

def run(k):
    n = 2*k+2
    L = 1 << n
    subsets = np.arange(L)
    pc = np.array([s.bit_count() for s in range(L)], dtype=np.uint8)
    valid = (pc >= 1) & (pc <= n-k)
    need = pc + k
    hist = Counter()
    count = 0
    closest = None

    def batch(raw):
        nonlocal closest
        rows = np.array(raw, dtype=np.uint16)
        union = np.zeros((len(raw), L), dtype=np.uint16)
        for i in range(n):
            b = 1 << i
            union[:, b:2*b] = union[:, :b] | rows[:, i:i+1]
        sizes = pc[union]
        passed = ~np.any((sizes < need) & valid, axis=1)
        if not passed.any():
            return False
        rows, union = rows[passed], union[passed]
        tight = (sizes[passed] == need) & valid
        removable = rows.copy()
        for i in range(n):
            b = 1 << i
            u = subsets[valid & ((subsets & b) != 0)]
            private = rows[:, i:i+1] & ~union[:, u ^ b]
            indispensable = np.bitwise_or.reduce(np.where(tight[:, u], private, 0), axis=1)
            removable[:, i] &= ~indispensable
        numbers = pc[removable].sum(axis=1)
        hist.update(map(int, numbers))
        ix = int(numbers.argmin())
        d = int(numbers[ix])
        if closest is None or d < closest[0]:
            closest = d, rows[ix].tolist(), removable[ix].tolist()
        if d == 0:
            direct(rows[ix].tolist(), k)
            return True
        return False

    buf = []
    for graph in candidates(k):
        buf.append(graph)
        count += 1
        if len(buf) == 128:
            if batch(buf):
                return True
            buf.clear()
    if buf and batch(buf):
        return True
    print("k,n,normalized candidates,expanding,removable-edge histogram,closest"
          " (number,G row masks,removable row masks):",
          k, n, count, sum(hist.values()), sorted(hist.items()), closest, flush=True)
    return False

for k in (2,3,4):
    if run(k):
        break
```
