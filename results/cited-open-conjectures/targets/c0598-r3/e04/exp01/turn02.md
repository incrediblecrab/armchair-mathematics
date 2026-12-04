```python
from itertools import combinations, combinations_with_replacement
from collections import Counter
import numpy as np

def bits(m):
    while m:
        b = m & -m
        yield b.bit_length() - 1
        m ^= b

def graph(n, edges):
    A = [0]*n
    for i,j in edges:
        assert i != j
        A[i] |= 1 << j
        A[j] |= 1 << i
    return A

def components(A, mask):
    while mask:
        live = mask & -mask
        seen = live
        while live:
            i = (live & -live).bit_length()-1
            live ^= 1 << i
            new = A[i] & mask & ~seen
            live |= new
            seen |= new
        yield seen
        mask ^= seen

def paths_cycles(A):
    n = len(A)
    full = (1 << n)-1
    counts = [0]*7
    cycles = []
    def walk(p, available):
        v = p[-1]
        k = len(p)
        if k == 1 or p[0] < v:
            counts[k] += 1
        if k == 4 and p[0] == min(p):
            for w in bits(A[v] & A[p[0]] & ~(A[p[1]] | A[p[2]])):
                if w > p[0] and w > p[1] and w not in p:
                    cycles.append(p+(w,))
        if k < 6:
            rest = available & ~(A[v] | (1 << v))
            for w in bits(A[v] & available):
                walk(p+(w,), rest)
    for i in range(n):
        walk((i,), full ^ (1 << i))
    assert len({tuple(sorted(c)) for c in cycles}) == len(cycles)
    return counts[1:], cycles

def guard(N, X, Ds):
    safe = [X & ~(N[i] | N[j]) for i,j in Ds]
    U = [X & ~m for m in N]
    while True:
        reply = []
        for u in U:
            t = X
            for d in safe:
                m = 0
                for s in bits(d & u):
                    m |= N[s]
                t &= m
                if not t:
                    break
            reply.append(t)
        new = []
        for x,m in enumerate(N):
            t = U[x]
            for y in bits(m):
                t &= reply[y]
                if not t:
                    break
            new.append(t)
        if new == U:
            return sum(t.bit_count() for t in U)
        U = new

def mobile(N, k):
    n = len(N)
    full = (1 << n)-1
    a = np.array(N,dtype=np.uint32)
    T = np.full((n,)*k, full, dtype=np.uint32)
    for j in range(k):
        dims = [1]*k
        dims[j] = n
        T &= ~a.reshape(dims)
    tab = np.zeros(((n+7)//8,256),dtype=np.uint32)
    for h in range(len(tab)):
        for m in range(1,256):
            b = m & -m
            j = 8*h + b.bit_length()-1
            tab[h,m] = tab[h,m ^ b] | (N[j] if j<n else 0)
    idx = tuple(zip(*combinations_with_replacement(range(n), k)))
    history = []
    nb = [list(bits(m)) for m in N]
    while True:
        rows = T[idx]
        history.append((sum(int(r).bit_count() for r in rows), int(np.count_nonzero(rows))))
        B = np.zeros_like(T)
        for h in range(len(tab)):
            B |= tab[h,(T >> (8*h)) & 255]
        for j in range(k):
            old = B.swapaxes(0,j)
            B = np.stack([np.bitwise_and.reduce(old[js],axis=0) for js in nb]).swapaxes(0,j)
        new = T & B
        if np.array_equal(T,new):
            return history
        T = new

def analyze(A,name):
    n = len(A)
    full = (1 << n)-1
    N = [a | 1 << i for i,a in enumerate(A)]
    assert list(components(A,full)) == [full]
    cnt, cycles = paths_cycles(A)
    assert cnt[-1] == 0
    def dominates(c):
        m = 0
        for i in c:
            m |= N[i]
        return m == full
    dom = next(c for k in range(1,n+1) for c in combinations(range(n),k) if dominates(c))
    H = Counter()
    static = {}
    dynsize = Counter()
    for c in cycles:
        ds = [tuple(sorted((c[i],c[(i+2)%5]))) for i in range(5)]
        ext = full ^ sum(1 << v for v in c)
        du = sum(guard(N,X,ds) for X in components(A,ext))
        dynsize[du] += 1
        for d in ds:
            if d not in static:
                outside = full & ~(N[d[0]] | N[d[1]])
                static[d] = any(guard(N,X,[d]) for X in components(A,outside))
        H[sum(static[d] for d in ds), bool(du)] += 1
    print(name, "path sets P1..P6",cnt,"gamma",len(dom),"witness",dom,
          "C5s",len(cycles),"(number of resistant static pairs, resists switching):",dict(H),
          "switching state counts across C5s:",dict(sorted(dynsize.items())),flush=True)
    for k in (1,2,3):
        print("  cops",k,"(trap states,covered placements) by iteration:",mobile(N,k),flush=True)

pairs = [set(p) for p in combinations(range(5),2)]
def pet(labels, cyclebag=False):
    return graph(len(labels),((i,j) for i,j in combinations(range(len(labels)),2)
                             if not pairs[labels[i]] & pairs[labels[j]]
                             or (cyclebag and j<5 and j-i in (1,4))))

analyze(pet([i for i in range(10) for _ in range(2)]),
        "doubled Petersen/static-guard control")
analyze(pet([0]*5 + [j for j in range(1,9) for _ in range(2)]+[9],True),
        "turn-1 substituted Petersen")
analyze([978,69,458,724,841,261376,2992031,333,3139317,345,1986912,2875424,
         2876448,3938656,498976,3299680,3168608,843040,3827008,1457472,893952,375104],
        "unrestricted SAT survivor 1")
analyze([210,357,74,372,361,261850,142783,97,90,3587104,3461728,3986016,
         2690592,2835040,2599968,2641440,1470496,3760736,85504,178176,200192,196096],
        "unrestricted SAT survivor 2")

# Test whether choosing the best induced C5, as well as ruling out
# dominating triples, suffices to rescue the restricted strategy.
edges = [(i,j) for i,j in combinations(range(10),2) if not pairs[i] & pairs[j]]
edges += list(combinations(range(10,15),2))
edges += [(i,10) for i in range(10)] + [(i,i+5) for i in range(10,15)]
edges += [(11,20),(20,21),(21,12)]
analyze(graph(22,edges),"all-cycle / high-domination control")
```
