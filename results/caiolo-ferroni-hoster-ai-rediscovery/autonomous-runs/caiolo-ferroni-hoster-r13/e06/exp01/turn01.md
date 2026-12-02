```python
from itertools import product
from math import comb, factorial, gcd
from functools import reduce, lru_cache
from collections import Counter
from time import monotonic

E = (1, 2, 4)
RMAX = 18
BITS = 128
BASE = 1 << BITS
# By flag inclusion-exclusion, ||g_j||_1 <= 4^(r-1) * 24!.
# Each flag-count polynomial has nonnegative coefficients and at q=1
# counts flags of the truncated Boolean lattice, at most 24!.
BOUND = 4**(RMAX-1) * factorial(24)
assert 2 * BOUND < BASE

def primitive(p):
    p = list(p)
    while p and not p[-1]:
        p.pop()
    if not p:
        return ()
    g = reduce(gcd, p, 0)
    return tuple(a // g for a in p)

def variations(s):
    t = [a > 0 for a in s if a]
    return sum(a != b for a, b in zip(t, t[1:]))

@lru_cache(None)
def sturm(p):
    # Ascending coefficients; all rescalings of Sturm terms are positive.
    assert p[0] and p[-1]
    a = primitive(p)
    b = primitive([i*a[i] for i in range(1, len(a))])
    seq = [a]
    while b:
        seq.append(b)
        div = b if b[-1] > 0 else tuple(-v for v in b)
        rem = a
        while len(rem) >= len(div):
            shift = len(rem) - len(div)
            lc, t = div[-1], rem[-1]
            g = gcd(lc, t)
            lc, t = lc // g, t // g
            rem = primitive([lc*v - (t*div[i-shift] if i >= shift else 0)
                             for i, v in enumerate(rem)])
        a, b = b, tuple(-v for v in rem)
    vm = variations([s[-1] * (-1)**(len(s)-1) for s in seq])
    v0 = variations([s[0] for s in seq])
    sqdeg = len(p) - len(seq[-1])
    return sqdeg, vm, v0

# L_n is the gamma representation of 1+x+...+x^n.
L = [(1,), (1,)]
for n in range(2, RMAX+1):
    L.append(tuple((-1)**i * comb(n-i, i) for i in range(n//2+1)))

def accumulate(out, vec, factor, sign):
    for j, b in enumerate(factor):
        m = sign*b
        for i, c in enumerate(vec):
            out[i+j] += m*c

def all_gamma(q):
    gauss = []
    for e in E:
        Q = q**e
        table = [[1]]
        for n in range(1, 9):
            old = table[-1]
            table.append([1] + [old[k-1] + Q**k * old[k]
                                for k in range(1, n)] + [1])
        gauss.append(table)

    # F = D^{-1}. Compute its bottom row via F D = I, then H* = F A.
    # A lower interval of type v is independent of the ambient ranks.
    # [u choose v] also counts supersets of increment u-v in residual type u.
    F = {(0,0,0): (1,)}
    for u in product(range(9), repeat=3):
        n = sum(u)
        target = min(u) >= 3 and len(set(u)) == 3
        if n == 0 or (n >= RMAX and not target):
            continue
        sums = [[0]*(k//2+1) for k in range(min(n,RMAX))]
        for i, gi in enumerate(gauss[0][u[0]]):
            for j, gj in enumerate(gauss[1][u[1]]):
                gij = gi*gj
                for k, gk in enumerate(gauss[2][u[2]]):
                    s = i+j+k
                    if s >= len(sums):
                        break
                    m = gij*gk
                    v = F[i,j,k]
                    row = sums[s]
                    for h, val in enumerate(v):
                        row[h] += m*val

        if n < RMAX:
            f = [0]*(n//2+1)
            for s, row in enumerate(sums):
                d = n-s
                accumulate(f, row, L[d], 1 if d%2 else -1)
            F[u] = tuple(f)
        if target:
            for r in range(9, min(n,RMAX)+1):
                g = [0]*((r-1)//2+1)
                # The single top contributes F_top; eliminate it with F D = I.
                for s in range(r):
                    d = r-s
                    accumulate(g, sums[s], L[d-1], 1 if d%2 else -1)
                assert all(v > 0 for v in g), (u,r)
                yield u, r, tuple(g)

def leading(v):
    # The coefficient bound implies 1/2 < v/BASE^deg < BASE/2.
    deg = ((2*v).bit_length()-1)//BITS
    place = 1 << (BITS*deg)
    lc = (v + place//2)//place
    assert 0 < lc <= BOUND and abs(v-lc*place)*BASE <= BOUND*place
    return deg, lc

def edges(deg, lc):
    hull = []
    for j in range(len(deg)):
        while len(hull) >= 2:
            a,b = hull[-2:]
            if (deg[b]-deg[a])*(j-b) > (deg[j]-deg[b])*(b-a):
                break
            hull.pop()
        hull.append(j)
    for a,b in zip(hull,hull[1:]):
        p = tuple(lc[j] if (deg[j]-deg[a])*(b-a) == (deg[b]-deg[a])*(j-a)
                  else 0 for j in range(a,b+1))
        yield a,b,primitive(p)

for q in (2, 3, 4, 8, BASE):
    start = monotonic()
    stats, degrees, edge_degrees = Counter(), Counter(), Counter()
    examples = []
    for u,r,g in all_gamma(q):
        stats["families"] += 1
        if q != BASE:
            sd,vm,v0 = sturm(primitive(g))
            degrees[(len(g)-1,sd,vm,v0)] += 1
            if vm-v0 != sd or sd != len(g)-1:
                examples.append((u,r,g,sd,vm,v0))
            if u == (3,4,5) and r == 9 and q == 2:
                print("checkpoint",u,r,q,g,(sd,vm,v0),flush=True)
        else:
            deg,lc = zip(*(leading(v) for v in g))
            strict = any(2*deg[j] < deg[j-1]+deg[j+1] for j in range(1,len(g)-1))
            stats["degree violations"] += strict
            if strict:
                examples.append(("degree",u,r,deg,lc))
            for a,b,p in edges(deg,lc):
                sd,vm,v0 = sturm(p)
                edge_degrees[(b-a,sd,vm-v0)] += 1
                if vm-v0 < sd:
                    stats["nonreal edges"] += 1
                    examples.append(("edge",u,r,a,b,p,deg,lc))
                elif sd < b-a:
                    stats["repeated-root edges"] += 1
                    if stats["repeated-root edges"] <= 3:
                        examples.append(("repeated",u,r,a,b,p))
            if (u,r) in [((3,4,5),9), ((6,7,8),18), ((8,7,6),18)]:
                print("hull checkpoint",u,r,deg,lc,list(edges(deg,lc)),flush=True)
    print("q =", q if q != BASE else "symbolic leading terms",
          dict(stats), "Sturm histogram",sorted(degrees.items()),
          "edge histogram",sorted(edge_degrees.items()),
          "seconds",round(monotonic()-start,2),flush=True)
    if examples:
        print("flagged examples",examples[:8],flush=True)
    sturm.cache_clear()
```
