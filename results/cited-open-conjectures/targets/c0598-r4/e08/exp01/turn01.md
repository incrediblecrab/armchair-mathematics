```python
from itertools import combinations, permutations
from collections import defaultdict, Counter
from functools import lru_cache
from importlib.util import find_spec
from shutil import which
import numpy as np

def from_edges(n, edges):
    A = [0] * n
    for i, j in edges:
        assert 0 <= i < n and 0 <= j < n and i != j
        A[i] |= 1 << j
        A[j] |= 1 << i
    return A

def extend(A, m):
    n = len(A)
    return [a | (((m >> i) & 1) << n) for i, a in enumerate(A)] + [m]

pairs = list(combinations(range(5), 2))
P = from_edges(10, ((i,j) for i,j in combinations(range(10), 2)
                    if set(pairs[i]).isdisjoint(pairs[j])))
B = from_edges(13, [(i,4+j) for i in range(4) for j in range(4) if i != j]
               + list(combinations(range(8,12),2))
               + [(8+i,j) for i in range(4) for j in (i,4+i,12)])
II = from_edges(6, [(i,(i+1)%6) for i in range(6)])
for m in (42,82,100,73,896,1590,1307,1197,9298,5220,3145):
    II = extend(II, m)

@lru_cache(None)
def edge_positions(k):
    return tuple(combinations(range(k), 2))

def signature(A, S):
    return sum(((A[S[i]] >> S[j]) & 1) << b
               for b,(i,j) in enumerate(edge_positions(len(S))))

def path_tables():
    leaf, internal, p6 = defaultdict(set), defaultdict(set), set()
    for k in (4,6):
        for p in permutations(range(k)):
            A = from_edges(k, zip(p, p[1:]))
            if k == 4:
                leaf[signature(A, range(4))].add(1 << p[0])
            else:
                internal[signature(A, range(5))].add(A[5])
                p6.add(signature(A, range(6)))
    return leaf, internal, p6

leaf, internal, p6 = path_tables()

def forbid(bad, A, k, table):
    n = len(A)
    cube = bad.reshape((2,)*n)
    for S in combinations(range(n), k):
        for t in table.get(signature(A, S), ()):
            sl = [slice(None)] * n
            for j, i in enumerate(S):
                sl[n-1-i] = (t >> j) & 1
            cube[tuple(sl)] = True

def dilator(A):
    T = np.empty(1 << len(A), np.uint32)
    T[0] = 0
    for i, a in enumerate(A):
        b = 1 << i
        T[b:2*b] = T[:b] | np.uint32(a | b)
    return T

def two_cops(A, h, dilation):
    # Ordered cop pairs for the calculation; count only the upper triangle.
    n = len(A)
    R = np.uint32((1 << h)-1)
    N = np.array([a | (1 << i) for i,a in enumerate(A)], np.uint32)
    W = R & ~(N[:,None] | N[None,:])
    moves = [[j for j in range(n) if (int(z) >> j) & 1] for z in N]
    d = max(map(len, moves))
    J = np.array([row + [row[0]]*(d-len(row)) for row in moves], dtype=np.intp)
    trace = []
    tri = np.triu_indices(n)
    while True:
        trace.append(sum(int(z).bit_count() for z in W[tri]))
        if trace[-1] == 0:
            break
        E = dilation[W]
        F = np.bitwise_and.reduce(E[J], axis=1)
        V = W & np.bitwise_and.reduce(F.T[J], axis=1).T
        if np.array_equal(V, W):
            break
        W = V
    assert np.array_equal(W, W.T)
    sizes = [int(z).bit_count() for z in W[tri]]
    assert min(sizes) > 0 or max(sizes) == 0
    return trace, min(sizes), max(sizes)

for name, A in [('Petersen',P), ('13-core',B), ('II',II)]:
    h = len(A)
    pathcount = sum(signature(A,S) in p6 for S in combinations(range(h),6))
    T = dilator(A)
    print(name, 'h,edges,P6,base two-cop (state trace,min,max):',
          h, sum(a.bit_count() for a in A)//2, pathcount, two_cops(A,h,T), flush=True)
    assert pathcount == 0
    bad = np.zeros(1 << h, bool)
    bad[0] = True
    forbid(bad, A, 4, leaf)
    after_leaf = np.count_nonzero(~bad)
    forbid(bad, A, 5, internal)
    legal = np.flatnonzero(~bad)
    print('nonempty masks -> pass leaf -> legal:', (1<<h)-1, after_leaf, len(legal),
          flush=True)
    degree, rounds, failures = Counter(), Counter(), []
    slow = None
    for raw in legal:
        m = int(raw)
        tr, lo, hi = two_cops(extend(A,m), h, T)
        degree[m.bit_count()] += 1
        if lo:
            failures.append((m,tr,lo,hi))
        else:
            rounds[len(tr)-1] += 1
            if slow is None or len(tr) > len(slow[1]):
                slow = (m,tr)
    print('legal by gateway degree:', sorted(degree.items()))
    print('cleared by strict deletion rounds:', sorted(rounds.items()),
          'slowest example (mask,trace):', slow)
    print('nonclearable:', len(failures), 'first 5 (mask,trace,min,max):', failures[:5],
          flush=True)

print('census resources:',
      {s:which(s) for s in ('geng','nauty-geng','cc','c++')},
      {s:bool(find_spec(s)) for s in ('pynauty','igraph','pysat')})
```
