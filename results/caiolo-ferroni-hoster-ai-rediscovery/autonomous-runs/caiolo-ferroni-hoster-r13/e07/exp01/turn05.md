```python
from itertools import product, combinations
from functools import reduce
from operator import or_
from math import comb
from time import monotonic
import sympy as sp

start = monotonic()

def explicit_lattice(v, m, r):
    # A witness is a projectively normalized nonzero vector with entries
    # zero or m-th roots of unity. Every annihilator is spanned by witnesses:
    # turn on just one unfixed connected component at a time.
    n = sum(v)
    cls = [j for j, a in enumerate(v) for _ in range(a)]
    atoms = [(i, -1, 0) for i in range(n)]
    for i, j in combinations(range(n), 2):
        for k in range(m if abs(cls[i] - cls[j]) == 1 else 1):
            atoms.append((i, j, k))
    masks = [0] * len(atoms)
    count = 0
    for first in range(n):
        for tail in product(range(-1, m), repeat=n-first-1):
            y = (-1,)*first + (0,) + tail
            bit = 1 << count
            for h, (i, j, k) in enumerate(atoms):
                active = y[i] == -1 if j == -1 else (
                    y[i] == y[j] == -1 or
                    min(y[i], y[j]) >= 0 and (y[i] - y[j]) % m == k)
                if active:
                    masks[h] |= bit
            count += 1
    assert count == ((m+1)**n-1)//m
    cur = [(1 << count)-1]
    sizes = [1]
    covers = []
    for h in range(1, r):
        ids = {}
        edges = []
        for u in cur:
            children = {u & t for t in masks}
            children.discard(u)
            edges.append(tuple(ids.setdefault(t, len(ids)) for t in children))
        cur = list(ids)
        assert all(t.bit_count() == ((m+1)**(n-h)-1)//m for t in cur)
        covers.append(edges)
        sizes.append(len(cur))
    covers.append([(0,)] * len(cur))
    sizes.append(1)
    assert sizes[1] == len(atoms)
    return sizes, covers

def incidence_quotient(sizes, covers):
    # Two source flats share a type only when the counts of upper flats of
    # *every already finalized type* agree, not merely their cover counts.
    r = len(sizes)-1
    codes = [[0]*n for n in sizes]
    profiles = [[()] for _ in sizes]
    Z, corank = [], []
    for q in reversed(range(r+1)):
        offset = len(Z)
        for t, p in enumerate(profiles[q]):
            assert len(p) == offset
            row = {j:c for j,c in enumerate(p) if c}
            row[offset+t] = 1
            Z.append(row)
            corank.append(r-q)
        if not q:
            break
        nt = len(profiles[q])
        # Chunk the target layer so no dense all-pairs relation is stored.
        tally = [[[0]*nt for _ in range(sizes[k])] for k in range(q)]
        for begin in range(0, sizes[q], 2048):
            end = min(begin+2048, sizes[q])
            groups = {}
            prev = [0]*sizes[q]
            for i in range(begin, end):
                bit = 1 << (i-begin)
                prev[i] = bit
                c = codes[q][i]
                groups[c] = groups.get(c,0) | bit
            for k in reversed(range(q)):
                prev = [reduce(or_, (prev[t] for t in children), 0)
                        for children in covers[k]]
                for row, bits in zip(tally[k], prev):
                    if bits:
                        for c, mask in groups.items():
                            row[c] += (bits & mask).bit_count()
        for k in range(q):
            old = profiles[k]
            ids = {}
            codes[k] = [ids.setdefault(old[c]+tuple(t),len(ids))
                        for c,t in zip(codes[k],tally[k])]
            profiles[k] = list(ids)
    return Z, corank

def defining_recurrence(Z, corank):
    mu, polys = [], []
    for i, row in enumerate(Z):
        mi = {i:1}
        for k, count in row.items():
            if k != i:
                for j, a in mu[k].items():
                    mi[j] = mi.get(j,0) - count*a
        mi = {k:a for k,a in mi.items() if a}
        mu.append(mi)
        if i == 0:
            polys.append([1])
            continue
        K = {}
        for k,a in mi.items():
            power = corank[i]-corank[k]
            for j,b in Z[k].items():
                if j == i:
                    continue
                h = corank[i]-corank[j]
                assert h > 0
                if j not in K:
                    K[j] = [0]*(h+1)
                K[j][power] += (-1)**h*a*b
        H = [0]*corank[i]
        for j, num in K.items():
            assert sum(num) == 0
            c = 0
            for k,a in enumerate(num[:-1]):
                c -= a
                for l,b in enumerate(polys[j]):
                    H[k+l] += c*b
            assert c == num[-1]
        assert H == H[::-1]
        polys.append(H)
    return polys[-1]

def sturm(a):
    x = sp.Symbol("x")
    p = sp.Poly.from_list(a[::-1],x,domain=sp.QQ).sqf_part()
    chain = p.sturm()
    def V(vals):
        s = [v>0 for v in vals if v != 0]
        return sum(1 for u,v in zip(s,s[1:]) if u != v)
    return (p.degree(), V([f.LC()*(-1)**f.degree() for f in chain]),
            V([f.nth(0) for f in chain]))

def run(v,m,r):
    sizes,covers = explicit_lattice(v,m,r)
    Z,c = incidence_quotient(sizes,covers)
    H = defining_recurrence(Z,c)
    R = r-1
    g = []
    for k in range(R//2+1):
        g.append(H[k] - sum(a*comb(R-2*j,k-j) for j,a in enumerate(g)))
    htest, gtest = sturm(H), sturm(g)
    print("v,m,r",v,m,r,"flat counts",sizes,"quotient types",len(Z),
          "H ascending",H,"G ascending",g,"direct Sturm H,G",htest,gtest,
          "elapsed",round(monotonic()-start,1),flush=True)
    if v == (1,2,3,1) and m == 2:
        assert g == [53550,1488660,3955511,764049]
    return htest == (R,R,0) and gtest == (R//2,R//2,0)

cases = [((1,2,3,1),2,7), ((1,2,3,1),3,7), ((4,1,1,2),2,7)]
for case in cases:
    if not run(*case):
        print("candidate requires investigation",case,flush=True)
        break
```
