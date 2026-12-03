```python
from itertools import combinations, permutations
from functools import reduce
from operator import or_
from collections import Counter
from math import prod

# Positive homogeneous representatives, in order A,B,C,D,E,F,X,Y,Z.
points = [(0,0,1), (1,0,1), (3,0,1), (0,1,1), (2,1,1), (7,1,1),
          (2,1,3), (21,3,10), (19,2,7)]
I, g, E = 511, 1 << 9, 1023

def det3(a,b,c):
    return (a[0]*(b[1]*c[2]-b[2]*c[1]) - a[1]*(b[0]*c[2]-b[2]*c[0])
            + a[2]*(b[0]*c[1]-b[1]*c[0]))

def parity(n):
    return -1 if n % 2 else 1

def mask(indices):
    return sum(1 << i for i in indices)

def subsets(s):
    a = s
    while True:
        yield a
        if not a:
            break
        a = (a-1) & s

def bareiss(a):
    sign = prev = 1
    for k in range(len(a)-1):
        h = next((i for i in range(k,len(a)) if a[i][k]), None)
        if h is None:
            return 0
        if h != k:
            a[h], a[k] = a[k], a[h]
            sign = -sign
        pivot = a[k][k]
        for i in range(k+1,len(a)):
            x = a[i][k]
            for j in range(k+1,len(a)):
                a[i][j], rem = divmod(pivot*a[i][j] - x*a[k][j], prev)
                assert rem == 0
        prev = pivot
    return sign*a[-1][-1]

def build(resolution):
    chi = {}
    def put(T, v):
        for p in permutations(range(3)):
            inv = sum(p[i] > p[j] for i,j in combinations(range(3),2))
            chi[tuple(T[i] for i in p)] = parity(inv)*v
    def c(*T):
        return chi.get(T,0)

    for T in combinations(range(9),3):
        v = det3(*(points[i] for i in T))
        if T == (6,7,8):
            assert v == 0
            v = resolution
        put(T, (v > 0) - (v < 0))
    for i,j in combinations(range(9),2):
        put((i,j,9), next(c(i,j,h) for h in range(9) if c(i,j,h)))

    quads = list(combinations(range(10),4))
    for i,j in combinations(range(10),2):
        for Q in quads:
            signs = {parity(h)*c(i,j,Q[h])*c(*(Q[:h]+Q[h+1:])) for h in range(4)}
            assert signs-{0} in (set(), {-1,1}), (resolution,i,j,Q)

    bases = [mask(T) for T in combinations(range(10),3) if c(*T)]
    primal_rank = [max((s & b).bit_count() for b in bases) for s in range(E+1)]
    dual_rank = [s.bit_count()-3+primal_rank[E^s] for s in range(E+1)]
    assert all(dual_rank[s] == s.bit_count() for s in range(E+1) if s.bit_count() <= 2)

    # Signed circuits of the extension are the cocircuits of its dual.
    coc = set()
    for Q in quads:
        signs = [parity(h)*c(*(Q[:h]+Q[h+1:])) for h in range(4)]
        p = mask(i for i,v in zip(Q,signs) if v > 0)
        n = mask(i for i,v in zip(Q,signs) if v < 0)
        if p | n:
            coc.update(((p,n),(n,p)))
    for p,n in coc:
        if p & g:
            z = E ^ (p|n)
            assert dual_rank[z] == z.bit_count() == 6  # normal crossing at every vertex

    # Formula (2), using the subset expansion of each minor's characteristic polynomial.
    rank = [dual_rank[s|g]-1 for s in range(I+1)]
    factors = Counter()
    for K in range(I):
        if any(rank[K|b] == rank[K] for b in (1<<i for i in range(9)) if not K&b):
            continue
        if any(rank[K^b] < rank[K] for b in (1<<i for i in range(9)) if K&b):
            continue
        rc = rank[I]-rank[K]
        beta = parity(rc-1)*sum(parity(a.bit_count())*(rank[I]-rank[K|a])
                                for a in subsets(I^K))
        rd = K.bit_count()-rank[K]
        mu = parity(rd)*sum(parity(a.bit_count()) for a in subsets(K)
                            if a.bit_count()-rank[K]+rank[K^a] == rd)
        if beta*mu:
            factors[(I^K).bit_count()] += beta*mu

    # For a fixed sign pattern, conformal compositions are just unions of supports.
    faces = {}
    feasible = 0
    dim = [6-dual_rank[E^u] for u in range(E+1)]
    for T in range(g,E+1):
        supports = [p|n for p,n in coc if not (p & ~T or n & T)]
        if reduce(or_,supports,0) != E:
            continue
        feasible += 1
        if any(not u&g for u in supports):
            continue
        family = {0}
        for u in supports:
            family.update([v|u for v in family])
        family.remove(0)
        assert all(u&g and dim[u] == 6-(E^u).bit_count() for u in family)
        faces[T] = family

    # Count distinct common feasible faces, not compositions or incidences with vertices.
    B = sorted(faces)
    entries = []
    for T in B:
        row = []
        for U in B:
            sep = T^U
            common = {v for v in faces[T] if not v&sep}
            assert common == {v for v in faces[U] if not v&sep}
            counts = [0]*7
            for v in common:
                assert dim[v]+sep.bit_count() <= 6
                counts[dim[v]] += 1
            row.append((sep.bit_count(), counts))
        entries.append(row)
    print("chi(XYZ) =", resolution, "feasible =", feasible, "bounded =", len(B),
          "RHS exponents =", dict(sorted(factors.items())))
    print("bounded positive-sign masks on ABCDEFXYZ (A is bit 0):", [T^g for T in B])
    return entries, factors

def qinteger(n,t):
    return sum(t**k for k in range(n))

nodes = (2,0,1,*range(3,121))
for resolution in (0,1,-1):
    entries, factors = build(resolution)
    mismatches = []
    for q in nodes:
        t = q*q
        powers = [(t-1)**k for k in range(7)]
        a = [[(-q)**d * sum(x*y for x,y in zip(counts,powers)) for d,counts in row]
             for row in entries]
        trace = sum(a[i][i] for i in range(len(a)))
        actual = bareiss(a)
        rhs = prod(qinteger(n,t)**e for n,e in factors.items())
        control = qinteger(9,t)**12 * qinteger(3,t)**9
        target = control * ((1+t**3+t**6) if resolution else 1)
        if q == 2:
            print("q=2: trace =", trace, "det =", actual, "control =", control,
                  "det/control quotient and remainder =", divmod(actual,control))
        if actual != rhs or actual != target:
            mismatches.append((q,actual,rhs,target))
            break
    print("first mismatch (q, direct, formula (2), control target):", mismatches,
          "distinct t nodes checked:", nodes.index(mismatches[0][0])+1 if mismatches else len(nodes),
          "degree bound in t:", 6*len(entries), flush=True)
```
