```python
from itertools import combinations
from collections import Counter
import numpy as np

k = 6
cycle = range(k)
traces = [s for s in range(1 << k)
          if s.bit_count() != 1 and
          s not in {(1 << i) | (1 << ((i+1) % k)) for i in cycle}]
perms = [[sum(1 << ((a + b*i) % k) for i in cycle if s >> i & 1)
          for s in range(1 << k)] for a in cycle for b in (-1, 1)]

def representatives(t):
    for S in combinations(traces, t):
        if S == min(tuple(sorted(p[s] for s in S)) for p in perms):
            yield S

def graph(S, m, table):
    # Bits: first the within-type unequal-index bits in trace order;
    # then, for each type pair, its equal-index and unequal-index bits.
    n = k + len(S)*m
    A = [0]*n
    def edge(u, v):
        A[u] |= 1 << v
        A[v] |= 1 << u
    for i in cycle:
        edge(i, (i+1) % k)
    for t, s in enumerate(S):
        for i in range(m):
            v = k + t*m + i
            for u in cycle:
                if s >> u & 1:
                    edge(u, v)
            if table >> t & 1:
                for j in range(i):
                    edge(k+t*m+j, v)
    shift = len(S)
    for t, u in combinations(range(len(S)), 2):
        for i in range(m):
            for j in range(m):
                if table >> (shift + int(i != j)) & 1:
                    edge(k+t*m+i, k+u*m+j)
        shift += 2
    return A

def bits(x):
    while x:
        b = x & -x
        yield b.bit_length()-1
        x ^= b

def connected(A):
    seen = todo = 1
    while todo:
        b = todo & -todo
        todo ^= b
        add = A[b.bit_length()-1] & ~seen
        todo |= add
        seen |= add
    return seen == (1 << len(A))-1

def has_path(A, length):
    allv = (1 << len(A))-1
    def extend(v, allowed, d):
        nxt = allowed & A[v]
        if d == length-1:
            return bool(nxt)
        rest = allowed & ~A[v]
        return any(extend(w, rest, d+1) for w in bits(nxt))
    return any(extend(v, allv ^ (1 << v), 1) for v in range(len(A)))

def dom3(A):
    B = [a | (1 << i) for i, a in enumerate(A)]
    full = (1 << len(A))-1
    return any((B[i] | B[j] | B[h]) == full
               for i,j,h in combinations(range(len(A)), 3))

def attractor(A, d):
    n = len(A)
    full = (1 << n)-1
    B = [a | (1 << i) for i,a in enumerate(A)]
    N = [list(bits(b)) for b in B]
    shape = (n,)*d
    immediate = np.zeros(shape, dtype=np.uint32)
    for axis in range(d):
        sh = [1]*d
        sh[axis] = n
        immediate |= np.array(B, dtype=np.uint32).reshape(sh)
    W = immediate.copy()
    rounds = 1
    first = 1 if np.any(W == full) else None
    while True:
        # Universal robber move (including pass), then existential joint cop move.
        Q = np.zeros_like(W)
        for v, b in enumerate(B):
            Q |= np.where((W & b) == b, np.uint32(1 << v), np.uint32(0))
        for axis in range(d):
            X = np.moveaxis(Q, axis, 0)
            Q = np.moveaxis(np.stack([np.bitwise_or.reduce(X[ns], axis=0)
                                      for ns in N]), 0, axis)
        Wnew = immediate | Q
        if np.array_equal(W, Wnew):
            return first
        W = Wnew
        rounds += 1
        if first is None and np.any(W == full):
            first = rounds

def has_hole(A, h):
    # Here h = 4 or 5, so a simple 2-regular subgraph must be connected.
    for T in combinations(range(len(A)), h):
        mask = sum(1 << v for v in T)
        if all((A[v] & mask).bit_count() == 2 for v in T):
            return True
    return False

def has_claw(A):
    return any(not ((A[x] & (1 << y | 1 << z)) or (A[y] >> z & 1))
               for a in A for x,y,z in combinations(bits(a), 3))

best = {}
for m in range(1, 7):
    for t in (0, 1, 2):
        counts = Counter()
        for S in representatives(t):
            for tab in range(1 << (t*t)):
                # For m=1 discard duplicate tables differing on unrealizable bits.
                if m == 1 and (tab & ((1 << t)-1) or
                               any(tab >> (t+2*j+1) & 1
                                   for j in range(t*(t-1)//2))):
                    continue
                A = graph(S, m, tab)
                if not connected(A):
                    continue
                counts["connected"] += 1
                if has_path(A, k):
                    continue
                counts["P6-free"] += 1
                if dom3(A):
                    continue
                counts["gamma>3"] += 1
                counts["without-empty" if 0 not in S else "with-empty"] += 1
                times = tuple(attractor(A, d) for d in (1,2,3))
                c = next((i for i,v in enumerate(times,1) if v is not None), 4)
                counts["c="+str(c) if c <= 3 else "c>3"] += 1
                rich = has_hole(A,4) and has_hole(A,5) and has_claw(A)
                counts["C4+C5+claw"] += int(rich)
                record = (t, len(A), m, S, tab, times)
                for key in ["any"] + (["rich"] if rich else []) + (["HIT"] if c>3 else []):
                    if key not in best or record[:5] < best[key][:5]:
                        best[key] = record
        print("m,t", m,t, dict(counts), flush=True)
print("Smallest survivors (t,n,m,trace masks,table,optimal cop-move bounds for d=1,2,3):", best)
```
