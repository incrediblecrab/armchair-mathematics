```python
from itertools import product, combinations_with_replacement
from math import comb, prod
import numpy as np

ALL = 511
pc = int.bit_count
cases = [(2,2,2), (2,2,3), (2,3,3), (3,3,3), (1,2,3)]
order = sorted(range(512), key=pc)

# Exact packed polynomial evaluation. By Theorem 4.9 each final H coefficient
# is bounded by 2^9 times the number of maximal flags, at most 2^9 * 27^9.
X = 1 << 96
B = [(-X)**e for e in range(10)]
A = [(-1)**e * sum(X**j for j in range(e+1)) for e in range(10)]

faceD = {
    (0,0):(227646,57787610,899421759,1926877485,340047768),
    (0,1):(79134,19968876,309809085,662182866,116641546),
    (0,2):(11618,2891094,44603349,95018466,16699710),
    (1,1):(25911,6519522,100931968,215362211,37880156),
    (1,2):(3577,890579,13724235,29200418,5125740),
    (2,2):(455,112794,1733115,3679345,644691),
}
def face(m,n):
    a = (1,m-3,(m-3)*(m-4)//2)
    b = (1,n-3,(n-3)*(n-4)//2)
    return tuple(sum(a[i]*b[j]*faceD[tuple(sorted((i,j)))][s]
                     for i,j in product(range(3), repeat=2)) for s in range(5))

def flat_counts(b):
    def line(a,c,h):
        return sum(1 << (3*x+y) for x,y in product(range(3), repeat=2)
                   if (a*x+c*y)%3 == h)
    special = [line(1,0,0), line(0,1,0), line(1,1,b)]
    lines = {line(a,c,h) for a,c in [(1,0),(0,1),(1,1),(1,2)] for h in range(3)}
    L = np.array(special + sorted(lines-set(special)), dtype=np.int16)
    cfg = np.array(list(product(*([range(3)]*3 + [range(2)]*9))), dtype=np.int8)
    size = cfg.sum(axis=1)
    support = np.bitwise_or.reduce(np.where(cfg != 0, L, 0), axis=1)
    inside = ((np.arange(512)[:,None] & L) == L).astype(np.int8)
    contained = np.ascontiguousarray(inside @ cfg.T)  # all counts <= 15
    weights = np.array([
        [prod(comb(m,int(a)) for m,a in zip(case,row)) for case in cases]
        for row in cfg[:,:3]
    ], dtype=np.int64)
    C = [[] for _ in range(512)]
    for U in range(512):
        # U is the exact set of identity columns in the flat. Other selected
        # columns must match outside U even after deleting any one extra row.
        # Hall's criterion is contained[U|v] < |v| for every nonempty v.
        ok = contained[U] == 0
        out = ALL ^ U
        v = out
        while v:
            ok &= contained[U|v] < pc(v)
            v = (v-1) & out
        hist = np.zeros((512,10,len(cases)), dtype=np.int64)
        np.add.at(hist, (U | support[ok], size[ok]), weights[ok])
        for i in range(9):
            if out & (1 << i):
                h = hist.reshape(-1,2,1 << i,10,len(cases))
                h[:,1] += h[:,0]
        v = out
        while v:
            T = U | v
            # Restriction to this flat is M(U) plus s coloops. C[T] lists
            # proper flats of M(T), the restriction to columns supported in T.
            for s,row in enumerate(hist[T,:pc(v)]):
                if row.any():
                    C[T].append((U,s,tuple(map(int,row))))
            v = (v-1) & out
    return C

def invert(C, case_index):
    F = [[] for _ in range(512)]
    for T in order:
        t = pc(T)
        K = 9-t
        low = [[0]*(K+1) for _ in range(t+1)]
        for U,s,counts in C[T]:
            d = t-pc(U)-s
            c = counts[case_index]
            if c:
                for j in range(K+1):
                    low[d][j] += c*F[U][s+j]
        for k in range(K+1):
            # F[T][k] = (A^{-1})_{bottom,top} on M(T) plus k coloops.
            if t+k == 0:
                F[T].append(1)
                continue
            z = 0
            for j in range(k+1):
                y = sum(low[d][j]*A[d+k-j] for d in range(1,t+1))
                if j < k:
                    y += F[T][j]*A[k-j]
                z += comb(k,j)*y
            F[T].append(-z)
        if T == ALL:
            val = F[T][0] + sum(low[d][0]*B[d] for d in range(1,10))
    h = [(val >> (96*i)) % X for i in range(9)]
    assert sum(a*X**i for i,a in enumerate(h)) == val and h == h[::-1]
    g = []
    for i in range(5):
        g.append(h[i]-sum(a*comb(8-2*j,i-j) for j,a in enumerate(g)))
    assert all(a > 0 for a in g)
    return tuple(g)

def signed_separators(g):
    def homogeneous(a,b):
        return sum(c*a**i*b**(4-i) for i,c in enumerate(g))
    return (g[4], -homogeneous(-3,1), homogeneous(-1,4),
            -homogeneous(-1,22), g[0])

for b in (0,1):
    C = flat_counts(b)
    grid = {k:face(k[1],k[2]) for k in combinations_with_replacement((1,2,3),3)
            if k[0] == 1}
    for ic,k in enumerate(cases):
        g = invert(C,ic)
        if k in grid:
            assert grid[k] == g, (b,k,grid[k],g)
        grid[k] = g
        print("grid",b,k,g,flush=True)
    differences = {}
    for q in combinations_with_replacement(range(3),3):
        v = [0]*5
        for u in product(*(range(i+1) for i in q)):
            w = (-1)**(sum(q)-sum(u))*prod(comb(i,j) for i,j in zip(q,u))
            g = grid[tuple(sorted(j+1 for j in u))]
            for j in range(5):
                v[j] += w*g[j]
        differences[q] = tuple(v)
    for k in product((1,2,3),repeat=3):
        recovered = [0]*5
        for q in product(range(3),repeat=3):
            w = prod(comb(a-1,i) for a,i in zip(k,q))
            for j,c in enumerate(differences[tuple(sorted(q))]):
                recovered[j] += w*c
        assert tuple(recovered) == grid[tuple(sorted(k))]
    signs = {q:signed_separators(v) for q,v in differences.items()}
    for q in differences:
        print("Newton",b,q,differences[q])
    print("componentwise minima",b,tuple(map(min,zip(*signs.values()))))
    print("non-strict rows",b,{q:v for q,v in signs.items() if min(v)<=0},flush=True)
```
