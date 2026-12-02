```python
from itertools import combinations, combinations_with_replacement, product
from collections import Counter
from math import comb
import sympy as sp

def residue(x):
    return sum((a & 1) << i for i, a in enumerate(x))

def hexnorm(x, y):
    return max(abs(x), abs(y), abs(x-y))

# If x5=m and x6=n, the coefficient l of v must be >= T=max(0,-m,-n).
# The minimum total vertex weight at fixed l is
# m+n+3*l+hexnorm(x1+2*l,x2+2*l)+hexnorm(x3,x4).
# Increasing l by delta costs 3*delta and can save at most 2*delta,
# so l=T is optimal, for real as well as integer decompositions.
hexballs = [[(x,y) for x in range(-r,r+1) for y in range(-r,r+1)
             if hexnorm(x,y) <= r] for r in range(7)]
table, small = [], []
for j in range(7):
    row = [0]*64
    pts = []
    for m,n in product(range(-j,j+1), repeat=2):
        T = max(0,-m,-n)
        r = j-m-n-3*T
        if r < 0:
            continue
        for a,b in hexballs[r]:
            for c,d in hexballs[r-hexnorm(a,b)]:
                x = (a-2*T,b-2*T,c,d,m,n)
                row[residue(x)] += 1
                if j <= 2:
                    pts.append(x)
    table.append(row)
    if j <= 2:
        small.append(pts)
print("Totals |jP|:", [sum(row) for row in table])
cum = [[sum(table[j][w] for j in range(2*k+1)) for w in range(64)]
       for k in range(4)]

def codes():
    for dim in range(7):
        for piv in combinations(range(6),dim):
            free = [(i,q) for i,p in enumerate(piv)
                    for q in range(p+1,6) if q not in piv]
            for flags in range(1 << len(free)):
                B = [1 << p for p in piv]
                for h,(i,q) in enumerate(free):
                    if (flags >> h) & 1:
                        B[i] |= 1 << q
                C = [0]
                for b in B:
                    C += [w ^ b for w in C]
                yield tuple(B), frozenset(C)

def invariants(C):
    L = tuple(sum(row[w] for w in C) for row in cum)
    h = tuple(sum((-1)**j*comb(8,j)*L[i-j] for j in range(i+1))
              for i in range(4))
    g = []
    for i in range(4):
        g.append(h[i]-sum(comb(7-2*a,i-a)*g[a] for a in range(i)))
    return L,h+h[::-1],tuple(g)

V = []
for off in (0,2):
    for a,b in ((1,0),(1,1),(0,1),(-1,0),(-1,-1),(0,-1)):
        x = [0]*6
        x[off:off+2] = [a,b]
        V.append(tuple(x))
V += [(0,0,0,0,1,0),(0,0,0,0,0,1),(-2,-2,0,0,-1,-1)]
# Facet combinatorics: two consecutive vertices of each hexagon and
# any two of the final three. Every pair in each S below is a hull edge.
cliques = []
for a,b in product(range(6),repeat=2):
    S = [V[i] for i in (a,(a+1)%6,6+b,6+(b+1)%6,12,13,14)]
    D = abs(int(sp.Matrix([[x-y for x,y in zip(p,S[0])]
                          for p in S[1:]]).det()))
    mids = frozenset(residue(p)^residue(q) for p,q in combinations(S,2))
    cliques.append((D,mids))
print("Base 7-cliques by original normalized volume:", Counter(D for D,_ in cliques))

# Additive encoding is injective on the sumsets below: the coordinate
# ranges in 2Q are shorter than the radix, including for negative digits.
def pack(x,z):
    return sum(a*64**i for i,a in enumerate((*x,z)))
Qpts = [(residue(x),pack(x,1-j)) for j in range(3) for x in small[j]]

seen, neg, old5, oldall, idpfail, survive = [Counter() for _ in range(6)]
profiles = Counter()
survivors = []
examples = {}
for B,C in codes():
    r = len(B)
    seen[r] += 1
    L,h,g = invariants(C)
    if min(g) >= 0:
        continue
    neg[r] += 1
    profiles[g] += 1
    forced = [D*(1 << r) for D,mids in cliques if not (C & mids)]
    copy5 = any(D == 5 and not (C & mids) for D,mids in cliques)
    if copy5:
        old5[r] += 1
    if B in ((),(8,)):
        print("Control basis,L,h*,gamma,forced volumes:", B,L,h,g,sorted(set(forced)))
    if any(v > 1 for v in forced):
        oldall[r] += 1
        continue
    A = [p for w,p in Qpts if w in C]
    assert len(A) == L[1]
    nsum = len({p+q for p,q in combinations_with_replacement(A,2)})
    if nsum != L[2]:
        assert nsum < L[2]
        idpfail[r] += 1
        examples.setdefault(("IDP",r),(B,L,g,L[2]-nsum))
        continue
    survive[r] += 1
    survivors.append((B,L,g))
assert tuple(seen[r] for r in range(7)) == (1,63,651,1395,651,63,1)
for name,stat in zip(("all","negative","retains volume-5 copy",
                      "any nonunit original clique","then fails 2-IDP",
                      "remaining"),(seen,neg,old5,oldall,idpfail,survive)):
    print(name, [stat[r] for r in range(7)], "total",sum(stat.values()))
print("Distinct negative profiles:",len(profiles),"; most frequent:",profiles.most_common(10))
print("Examples of IDP exclusions (basis masks,L,gamma,missing):",examples)
print("First 24 remaining (basis masks,L,gamma):",survivors[:24])
```
