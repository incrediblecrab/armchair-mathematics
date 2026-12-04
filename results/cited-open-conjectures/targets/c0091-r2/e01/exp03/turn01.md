```python
from itertools import product, permutations, combinations
from functools import reduce
from tempfile import NamedTemporaryFile
import numpy as np

K = range(4)
S = [s for s in product(K, repeat=4) if s[0] != s[1] and s[2] != s[3]]
idx = {s: i for i, s in enumerate(S)}
ren = np.array([[idx[tuple(h[x] for x in s)] for s in S] for h in permutations(K)])
def cycles(n, normalize=False):
    return np.array([s for s in product(K, repeat=n)
                     if (not normalize or s[:2] == (0, 1))
                     and all(s[i-1] != s[i] for i in range(n))], dtype=np.int8)

O, Q = cycles(8, True), cycles(4)
def allowed(A):
    a = A[:, :, None]
    b, c = np.roll(a, 1, axis=1), np.roll(a, -1, axis=1)
    x = np.arange(4)
    return (a != x) & (((b == c) & (b != x)) | ((b != c) & ((b == x) | (c == x))))
AO, AQ = allowed(O), allowed(Q)
assert np.all(AO.sum(axis=2) == 2)
ext = np.nonzero(AO)[2].reshape(len(O), 8, 2)
si = np.full((4,)*4, -1, dtype=int)
for i, s in enumerate(S):
    si[s] = i

def relation(p, r, q, m):
    # m[j] is the octagon neighbour of square vertex j.
    ok = np.ones((len(O), len(Q)), dtype=bool)
    for j, v in enumerate(m):
        ok &= AO[:, v, :][:, Q[:, j]] & AQ[:, j, :][:, O[:, v]].T
    t = np.flatnonzero(ok.any(axis=1))
    base = np.zeros((144, 144), dtype=bool)
    for a, b, c, d in product(range(2), repeat=4):
        L = si[ext[t, 0, a], O[t, 0], ext[t, p, b], O[t, p]]
        R = si[O[t, r], ext[t, r, c], O[t, q], ext[t, q, d]]
        base[L, R] = True
    i, j = np.nonzero(base)
    ans = np.zeros_like(base)
    ans[ren[:, i], ren[:, j]] = True
    return ans

tiles, mats = [], []
for p, r, q in product(range(1,8,2), (2,4,6), range(1,8,2)):
    if p == q:
        continue
    unused = sorted(set(range(8)) - {0,p,r,q})
    for m in permutations(unused):
        if m[0] == unused[0] and m[1] < m[3]:  # modulo square dihedral symmetry
            tiles.append((p,r,q,*m))
            mats.append(relation(p,r,q,m))
M = np.array(mats)
assert len(M) == 108
with NamedTemporaryFile(prefix="octagon-seams-", suffix=".npz", delete=False) as f:
    np.savez_compressed(f, tiles=tiles, M=M)
    print("Transfer data:", f.name)
def mul(a,b):
    # At most 144 summands, so uint8 cannot overflow for Boolean inputs.
    return (a.astype(np.uint8) @ b.astype(np.uint8)) != 0
I = np.eye(144, dtype=bool)
def powers(a,n):
    out = [I]
    for _ in range(n):
        out.append(mul(out[-1], a))
    return out
def walk(word, start):
    suffix = [I]
    for a in reversed(word):
        suffix.append(mul(a, suffix[-1]))
    v, path = start, [S[start]]
    for j,a in enumerate(word):
        v = int(np.flatnonzero(a[v] & suffix[len(word)-1-j][:,start])[0])
        path.append(S[v])
    assert v == start
    return path

C = M.all(axis=0)
P = powers(C,9)
tr = lambda a: int(a.trace())
print("Cycles normalized octagon / labelled square:",len(O),len(Q))
print("Distinct relations:",len({a.tobytes() for a in M}),"size range:",
      min(int(a.sum()) for a in M),max(int(a.sum()) for a in M))
print("Common entries:",int(C.sum()),"common diagonal counts lengths 1..9:",list(map(tr,P[1:])))
for k in (1,3,5,7,9):
    both = np.flatnonzero(P[k].diagonal() & P[2].diagonal())
    if len(both):
        v = int(both[0])
        print("Universal odd walk:",walk([C]*k,v),"universal +2:",walk([C]*2,v))
        break

const5 = [tr(powers(a,5)[5]) for a in M]
print("Constant five-tile words, diagonal histogram:",dict(zip(*[x.tolist() for x in np.unique(const5,return_counts=True)])))
flex = [bool((mul(a,P[4]).diagonal() & P[2].diagonal()).any()) for a in M]
print("Tile types accepting one specific tile + four common transitions and arbitrary +2:",sum(flex))
print("First nonflexible tile:",next((t for t,b in zip(tiles,flex) if not b),None))

# Independently verify an explicit necklace against the graph definitions.
from pysat.solvers import Glucose3
def graph(word):
    n = len(word)
    E = set()
    def edge(a,b):
        E.add(tuple(sorted((a,b))))
    for i,t in enumerate(word):
        p,r,q,*m = tiles[t]
        h,z = 12*i,12*((i+1)%n)
        for j in range(8): edge(h+j,h+(j+1)%8)
        for j in range(4):
            edge(h+8+j,h+8+(j+1)%4)
            edge(h+8+j,h+m[j])
        edge(h+r,z)
        edge(h+q,z+tiles[word[(i+1)%n]][0])
    N = [[] for _ in range(12*n)]
    for u,v in E:
        N[u].append(v); N[v].append(u)
    assert all(len(s)==3 for s in N)
    return E,N
def check(word):
    E,N = graph(word)
    def x(v,a): return 4*v+a+1
    with Glucose3() as g:
        for v in range(len(N)):
            g.add_clause([x(v,a) for a in K])
            for a,b in combinations(K,2): g.add_clause([-x(v,a),-x(v,b)])
        for u,v in E:
            for a in K: g.add_clause([-x(u,a),-x(v,a)])
        for ns in N:
            for s in product(K,repeat=3):
                if len(set(s)) != 2:
                    g.add_clause([-x(v,a) for v,a in zip(ns,s)])
        sat = g.solve()
        if sat:
            model = set(g.get_model())
            col = [next(a for a in K if x(v,a) in model) for v in range(len(N))]
            assert all(col[u]!=col[v] for u,v in E)
            assert all(len({col[u] for u in ns})==2 for ns in N)
        else:
            assert len(word)==5
            col = []
            for i in range(5):
                a,b=(2*i)%5,(2*i+1)%5
                c,d=sorted(set(range(5))-{a,b})[:2]
                col += [a,b]*4+[c,d]*2
            assert all(col[u]!=col[v] for u,v in E)
            assert all(len({col[u] for u in ns})==2 for ns in N)
    A = reduce(mul,(M[t] for t in word))
    assert bool(tr(A)) == sat
    print("Word tiles (p,r,q,m0,m1,m2,m3):",[tiles[t] for t in word])
    print("Product diagonal:",tr(A),"four-SAT:",sat,"verified colouring:",
          ["".join(map(str,col[i:i+12])) for i in range(0,len(N),12)])
hard = int(np.argmin(const5))
check([hard]*5)
check([0,31,53,79,107])
```
