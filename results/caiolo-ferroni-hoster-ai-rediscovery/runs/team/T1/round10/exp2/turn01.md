```python
from collections import Counter, defaultdict
from fractions import Fraction
from itertools import permutations, product
from math import comb
import numpy as np
import sympy as sp

n, r = 16, 12
N = 1 << n
masks = np.arange(N, dtype=np.int32)
size = np.array([s.bit_count() for s in range(N)], dtype=np.int16)
t = sp.symbols("t")

def ranks(p, cycle):
    pi = dict(zip(cycle, cycle[1:] + cycle[:1]))
    cells = [(i,j) for i in range(5) for j in range(5)
             if i == 0 or j == 0 or j == i or j == pi[i]]
    assert len(cells) == n
    cols = np.array([(1,i,j,i*j) for i,j in cells], dtype=np.int32)
    normals = np.array([(0,)*k + (1,) + u for k in range(4)
                        for u in product(range(p), repeat=3-k)], dtype=np.int32)
    sections = ((normals @ cols.T % p == 0) @ (1 << np.arange(n)))
    count = np.bincount(sections, minlength=N)
    for k in range(n):
        v = count.reshape(-1, 2, 1 << k)
        v[:,0] += v[:,1]
    # The annihilator of a rank-j subset has (p^(4-j)-1)/(p-1) projective points.
    primal = np.full(N, -1, dtype=np.int16)
    for j in range(5):
        primal[count == (p**(4-j)-1)//(p-1)] = j
    assert primal.min() == 0 and primal[-1] == 4
    dual = size - 4 + primal[::-1]
    assert dual[0] == 0 and dual[-1] == r
    match = sum(1 << k for k,(i,j) in enumerate(cells) if j == pi[i])
    return primal, dual, int(primal[match])

def flats(rank):
    f = np.ones(N, dtype=bool)
    for i in range(n):
        b = 1 << i
        f &= ((masks & b) != 0) | (rank[masks | b] > rank)
    return f

def gamma_from_flats(dual):
    flat = flats(dual)
    assert flat[0] and flat[-1]
    # A[S] sums (-1)^k F^*_{0,W} over processed flats W contained in S.
    A = np.zeros((N,r+1), dtype=np.int64)
    totals = []
    for k in range(r+1):
        ids = np.flatnonzero(flat & (dual == k))
        if k == 0:
            assert ids.tolist() == [0]
            F = np.ones((1,1), dtype=np.int64)
        else:
            assert np.abs(A).max() < 2**54
            a = A[ids,:k+1]
            # By symmetry of lower F's, Prop. 4.6 gives
            # (1-x)F_k = (-1)^(k+1) (a(x)-x^(k+1)a(1/x)).
            d = a.copy()
            d[:,1:] -= a[:,k:0:-1]
            F = np.cumsum(d, axis=1)
            if k % 2 == 0:
                F = -F
            assert np.array_equal(F, F[:,::-1]) and F.min() >= 0
        assert int(F.max()) * len(ids) < 2**58
        totals.append(list(map(int, F.sum(axis=0))))
        z = np.zeros((N,k+1), dtype=np.int64)
        z[ids] = F
        for bit in range(n):
            v = z.reshape(-1, 2, 1 << bit, k+1)
            v[:,1] += v[:,0]
        if k % 2:
            A[:,:k+1] -= z
        else:
            A[:,:k+1] += z
    # Compare both expressions for H^* in Prop. 4.7.
    xH = [(-1)**r * int(c) for c in A[-1]]
    H = [0]*(r+1)
    for k, row in enumerate(totals):
        for j,c in enumerate(row):
            H[r-k+j] += (-1)**(r-k)*c
    assert xH == [0]+H[:-1] and H[-1] == 0
    H.pop()
    assert H == H[::-1]
    rem = H.copy()
    g = []
    for j in range((r-1)//2+1):
        c = rem[j]
        g.append(c)
        for i in range(r-2*j):
            rem[j+i] -= c * comb(r-1-2*j,i)
    assert not any(rem)
    return tuple(g)

groups = defaultdict(list)
lines_seen = set()
matching = Counter()
for p in (5,7):
    for tail in permutations(range(1,5)):
        cycle = (0,) + tail
        pr, du, mr = ranks(p, cycle)
        f = flats(pr)
        lines = masks[f & (pr == 2)]
        planes = masks[f & (pr == 3)]
        longlines = lines[size[lines] >= 3]
        linehist = tuple(sorted(Counter(map(int,size[lines])).items()))
        lines_seen.add(linehist)
        planehist = Counter(map(int,size[planes]))
        caps = Counter(int(size[h]) for h in planes if not np.any((longlines & h) == longlines))
        g = gamma_from_flats(du)
        groups[g].append((p, tail, (caps[4],caps[5])))
        matching[p,mr] += 1
        if p == 5 and tail in [(1,2,3,4),(1,2,4,3)]:
            print("initial",cycle,"matching rank",mr,"plane sizes",sorted(planehist.items()),
                  "cap4,cap5",(caps[4],caps[5]),"G ascending",g,flush=True)
    print("finished field",p,flush=True)

print("line histograms",lines_seen,"matching ranks",sorted(matching.items()))
print("distinct overall / F5 / F7",len(groups),
      *(sum(any(v[0] == p for v in vs) for vs in groups.values()) for p in (5,7)))
sturm = Counter()
for g,vs in sorted(groups.items()):
    P = sp.Poly.from_list(list(reversed(g)),t,domain=sp.QQ)
    Q = P.sqf_part()
    seq = Q.sturm()
    def V(values):
        signs = [1 if v > 0 else -1 for v in values if v != 0]
        return sum(a != b for a,b in zip(signs,signs[1:]))
    variations = (V([s.LC()*(-1)**s.degree() for s in seq]),
                  V([s.eval(0) for s in seq]), V([s.LC() for s in seq]))
    sturm[P.degree(),Q.degree(),variations] += 1
    print("G",g,"counts(F5,F7)",tuple(sum(v[0]==p for v in vs) for p in (5,7)),
          "cap types",sorted({v[2] for v in vs}))
print("Sturm (degree,square-free degree,V(-inf,0,+inf))",dict(sturm))

def numerator(g,y):
    a,b = y.numerator,y.denominator
    return sum(c*(-a)**i*b**(len(g)-1-i) for i,c in enumerate(g))

if all(len(g)==6 and g[0]>0 and g[-1]>0 for g in groups):
    ys = [Fraction(2)**e for e in range(-40,41)]
    cuts = []
    start = 0
    for j in range(1,5):
        good = [all((-1)**j*numerator(g,y)>0 for g in groups) for y in ys]
        i = next((i for i in range(start,len(ys)) if good[i]),None)
        if i is None:
            break
        end = next((k for k in range(i+1,len(ys)) if not good[k]),len(ys))
        cuts.append(ys[(i+end-1)//2])
        start = end
    print("common y cuts for G(-y)",list(map(str,cuts)))
    print("min signed integer numerators at 0 and cuts",
          [min((-1)**j*numerator(g,y) for g in groups)
           for j,y in enumerate([Fraction(0)]+cuts)],
          "min leading",min(g[-1] for g in groups))
```
