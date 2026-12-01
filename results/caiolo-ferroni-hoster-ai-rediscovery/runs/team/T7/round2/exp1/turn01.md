```python
from collections import Counter, defaultdict
from fractions import Fraction
from itertools import product
from math import comb
import numpy as np

def disc(q):
    a, b, c = q
    return b*b - 4*a*c

def chow(r, q):
    return tuple(sum(v*comb(r-1-2*j, k-j) for j,v in enumerate(q)
                     if 0 <= k-j <= r-1-2*j) for k in range(r))

def bits(s):
    while s:
        b = s & -s
        yield b
        s ^= b

def labels(s):
    return tuple(b.bit_length() for b in bits(s))

def setup(r, p):
    cols = [(i,) for i in range(r)] + [
        (0,1), (0,2), (1,2), (0,1,2), tuple(range(r)),
        (0,3), (1,4), (2,r-1), (3,4), (0,3,r-1)]
    normals = [v for v in product(range(p), repeat=r)
               if next((x for x in v if x), 0) == 1]
    perp = [sum(1 << i for i,v in enumerate(normals)
                if sum(v[k] for k in col) % p == 0) for col in cols]
    n = 1 << len(cols)
    ann = [(1 << len(normals))-1] * n
    largest = {ann[0]: 0}
    for s in range(1,n):
        b = s & -s
        ann[s] = ann[s ^ b] & perp[b.bit_length()-1]
        largest[ann[s]] = s  # The closure is the largest mask with this annihilator.
    rank_by_size = {(p**(r-k)-1)//(p-1): k for k in range(r+1)}
    rk = [rank_by_size[z.bit_count()] for z in ann]
    cl = [largest[z] for z in ann]
    assert cl[7] == 7 | (15 << r)
    assert rk[7 << r] == (2 if p == 2 else 3)
    return cl, rk, tuple(largest.values())

def flag_check(r, levels):
    # Count flags by rank set using containment, without any edge labels.
    L = [np.array(sorted(layer), dtype=np.int64) for layer in levels]
    end = {}
    f = [1] + [0]*((1 << (r-1))-1)
    for k in range(1,r):
        b = 1 << (k-1)
        end[b] = np.ones(len(L[k]), dtype=np.int64)
        f[b] = len(L[k])
        for j in range(1,k):
            inc = ((L[k][:,None] & L[j]) == L[j]).astype(np.int64)
            for s in range(1 << (j-1), 1 << j):
                end[b | s] = inc @ end[s]
                f[b | s] = int(end[b | s].sum())
    h = f[:]
    for i in range(r-1):
        for s in range(len(h)):
            if s & (1 << i):
                h[s] -= h[s ^ (1 << i)]
    assert min(h) >= 0
    q = [0]*3
    for A in range(1 << (r-2)):
        if not (A & (A << 1)):
            q[A.bit_count()] += h[(len(h)-1) ^ A]
    return tuple(q)

def count(r, mask, cl, rk, full_flats):
    E = (1 << (r+5))-1 | (mask << (r+5))
    levels = [set() for _ in range(r+1)]
    for z in full_flats:
        f = z & E
        levels[rk[f]].add(f)
    assert levels[0] == {0} and levels[r] == {E}
    def covers(f):
        outside = E ^ f
        while outside:
            b = outside & -outside
            h = cl[f | b] & E
            yield h, b  # b is the least column of h minus f.
            outside &= ~h
    paths = {0: {(E+1, False, 0): 1}}
    for k in range(r-2):
        nxt = defaultdict(Counter)
        for f, states in paths.items():
            for h,b in covers(f):
                out = nxt[h]
                for (prev, up, j), n in states.items():
                    asc = prev < b
                    if not (up and asc):
                        out[b, asc, j+asc] += n
        paths = nxt
    groups = defaultdict(list)
    for f, states in paths.items():
        for h,b in covers(f):
            a = (E ^ h) & -(E ^ h)
            if b <= a:
                continue
            q = [0]*3
            for (prev, up, j), n in states.items():
                asc = prev < b
                if not (up and asc):
                    q[j+asc] += n
            if any(q):
                groups[tuple(q)].append((f,h))
    G = tuple(sum(len(v)*q[j] for q,v in groups.items()) for j in range(3))
    assert G == flag_check(r, levels), (r,mask,G)
    return G, groups

def witness(q, v):
    # D(q+s*v) = A*s^2 + B*s + C on the entire nonnegative half-line.
    a,b,c = q
    d,e,f = v
    A, B, C = disc(v), 2*b*e-4*(a*f+c*d), disc(q)
    if C < 0:
        return Fraction(0)
    if A+B+C < 0:
        return Fraction(1)
    if A < 0:
        s = 2
        while A*s*s+B*s+C >= 0:
            s *= 2
        return Fraction(s)
    if A == 0 and B < 0:
        return Fraction(C//(-B)+1)
    if A > 0 and B < 0 and B*B > 4*A*C:
        return Fraction(-B, 2*A)
    return None

result = {}
rank_types = defaultdict(set)
for r,p in product((5,6), (2,3)):
    cl,rk,flats = setup(r,p)
    totals, failures = [], []
    counts = Counter()
    for mask in range(32):
        G, groups = count(r, mask, cl, rk, flats)
        D = disc(G)
        result[r,p,mask] = G
        totals.append((D, Fraction(D,G[1]**2), mask, G))
        if D < 0:
            print("GLOBAL HIT",r,p,mask,G,D,chow(r,G),flush=True)
        rank_types[r].update(groups)
        qs = sorted(groups)
        n = sum(map(len,groups.values()))
        counts["terminal contributions"] += n
        counts["unordered pairs"] += comb(n,2)
        bad = 0
        for i,q in enumerate(qs):
            for v in qs[i:]:
                m = (comb(len(groups[q]),2) if q == v else len(groups[q])*len(groups[v]))
                if not m:
                    continue
                s = witness(q,v)
                if s is not None:
                    bad += m
                    if not failures:
                        first = groups[q][0]
                        second = groups[v][int(q == v)]
                        mix = tuple(x+s*y for x,y in zip(q,v))
                        assert disc(mix) < 0
                        failures.append((mask,tuple(map(labels,first)),q,
                                         tuple(map(labels,second)),v,str(s),str(disc(mix))))
        counts["incompatible pairs"] += bad
        counts["matrices with local failure"] += bool(bad)
    lo, hi = min(totals), max(totals)
    rel = min(totals,key=lambda z:z[1])
    print("rank,field",r,p,"D range",(lo[0],hi[0]),"min (mask,G)",lo[2:],
          "min D/b² (ratio,mask,G)",str(rel[1]),rel[2:],
          "all a,b,c positive",all(min(z[3])>0 for z in totals),
          "full mask G",totals[-1][3],flush=True)
    print("local counts",dict(counts),"first failure",failures,flush=True)

for r in (5,6):
    T = rank_types[r]
    # Look for a single small rational separating point across both fields and all masks.
    grid = sorted({Fraction(-i,j) for i in range(1,33) for j in range(1,33)},
                  key=lambda z:(abs(z.numerator)+z.denominator,z.denominator))
    u = next((x for x in grid if all(a+b*x+c*x*x<=0 for a,b,c in T)),None)
    print("rank",r,"distinct local triples",len(T),"separator",u,
          "max q(separator)",max(a+b*u+c*u*u for a,b,c in T) if u is not None else None)
    pairs = [(result[r,2,m], result[r,3,m]) for m in range(32)]
    print("F3 strictly increases each gamma coordinate:",
          [sum(v[j]>q[j] for q,v in pairs) for j in range(3)],
          "F3 decreases normalized D:",
          sum(Fraction(disc(v),v[1]**2)<Fraction(disc(q),q[1]**2) for q,v in pairs))
```
