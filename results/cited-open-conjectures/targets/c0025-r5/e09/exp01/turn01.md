```python
from collections import Counter
from fractions import Fraction
from itertools import combinations
from math import gcd, isqrt
from random import Random
from shutil import which

import sympy as sp
from sympy.combinatorics import Permutation, PermutationGroup

print("Local GAP:", which("gap"), flush=True)

# Work in M22, the point stabilizer in this degree-23 model of M23.
a = Permutation(list(range(1, 23)) + [0])
b = Permutation([[i-1 for i in c] for c in [
    (3,17,10,7,9), (4,13,14,19,5), (8,18,11,12,23), (15,20,22,21,16)
]], size=23)
M23 = PermutationGroup([a, b])
assert M23.order() == 10200960
N = 443520
gens = []
for t in M23.stabilizer(22).generators:
    u = Permutation(t.array_form[:22])
    if not gens or not PermutationGroup(gens).contains(u):
        gens.append(u)
        if PermutationGroup(gens).order() == N:
            break
assert PermutationGroup(gens).order() == N
gens = [bytes(g.array_form) for g in gens]
one = bytes(range(22))

def tab(p):
    return p.ljust(256, b"\0")

def inv(p):
    r = bytearray(len(p))
    for i, j in enumerate(p):
        r[j] = i
    return bytes(r)

gt = [tab(g) for g in gens]
gi = [inv(g) for g in gens]
elements = [one]
cls = {one: -1}
for x in elements:
    for t in gt:
        y = x.translate(t)
        if y not in cls:
            cls[y] = -1
            elements.append(y)
assert len(elements) == N

reps, sizes = [], []
for x in elements:
    if cls[x] >= 0:
        continue
    c = len(reps)
    reps.append(x)
    orbit = [x]
    cls[x] = c
    for y in orbit:
        for t, h in zip(gt, gi):
            z = h.translate(tab(y.translate(t)))
            if cls[z] < 0:
                cls[z] = c
                orbit.append(z)
    sizes.append(len(orbit))
assert sum(sizes) == N
C = len(reps)
cen = [N//s for s in sizes]
powers, orders = [], []
for x in reps:
    p, v, t = one, [0], tab(x)
    while True:
        p = p.translate(t)
        v.append(cls[p])
        if p == one:
            break
    powers.append(v)
    orders.append(len(v)-1)
print("Ordinary classes (id, order, centralizer):", list(zip(range(C), orders, cen)))

# A rational class is the union of the classes of coprime powers.
rat = sorted({tuple(sorted({powers[i][j] for j in range(1, m+1) if gcd(j,m)==1}))
              for i, m in enumerate(orders)})
rid = {c: k for k, orb in enumerate(rat) for c in orb}
rsizes = [sum(sizes[c] for c in orb) for orb in rat]
inverse_class = [cls[inv(x)] for x in reps]

# Recover Galois-orbit sums of irreducibles by exact diagonalization of
# convolution with a rational central element. On the ordinary class
# algebra the eigenvalue multiplicity is the number of irreducibles in
# that orbit, provided the rational-class eigenvalues are distinct.
rng = Random(224325)
while True:
    w = [rng.randrange(1, 10**7) for _ in rat]
    wc = [w[rid[i]] for i in range(C)]
    A = []
    for x in reps:
        h, row = tab(x), [0]*C
        for y, i in cls.items():
            row[inverse_class[i]] += wc[cls[y.translate(h)]]
        A.append(row)
    B = sp.Matrix([[sum(A[o[0]][j] for j in p) for p in rat] for o in rat])
    eig = B.eigenvects()
    if len(eig) == len(rat):
        break
A = sp.Matrix(A)
chars = []
for lam, mult, vecs in eig:
    assert mult == 1 and lam.is_Integer
    s = C - (A-lam*sp.eye(C)).rank()
    v = [x/vecs[0][rid[0]] for x in vecs[0]]
    d2 = N/(s*sum(n*x*x for n,x in zip(rsizes,v)))
    d = isqrt(int(d2))
    assert d*d == d2
    row = [s*d*v[rid[i]] for i in range(C)]
    assert all(x.is_Integer for x in row)
    chars.append((s, tuple(map(int, row))))
chars.sort(key=lambda t: (t[1][0], t[1]))
assert chars[0] == (1, (1,)*C)
assert all(sum(n*x*y for n,x,y in zip(sizes,u,v)) == (s*N if i==j else 0)
           for i,(s,u) in enumerate(chars) for j,(_,v) in enumerate(chars))
print("Rational constituents (orbit size, total degree):", [(s,v[0]) for s,v in chars])

def cycles(x):
    out, seen = [], set()
    for i in range(22):
        if i not in seen:
            cy = []
            while i not in seen:
                seen.add(i)
                cy.append(i)
                i = x[i]
            out.append(tuple(cy))
    return out

# Rebuild small actual coset actions as orbits of subsets. In particular
# the 7-cycles and their extensions by a fixed point distinguish octads
# through one or neither of the two coordinates fixed by M22 in M24.
seeds = {(0,), (0,1)}
for x in reps:
    cy = cycles(x)
    fixed = tuple(c[0] for c in cy if len(c)==1)
    if len(fixed) == 6:
        seeds.add(fixed)
    for c in cy:
        if len(c) in (7,11):
            seeds.add(tuple(sorted(c)))
        if len(c)==7:
            seeds.add(tuple(sorted(c+fixed)))
    for c,d in combinations((c for c in cy if len(c)==5), 2):
        seeds.add(tuple(sorted(c+d)))

def image(S, p):
    return tuple(sorted(p[i] for i in S))

indices = (22,77,176,231,330,616,672)
actual = {}
done = set()
for S in sorted(seeds):
    if S in done:
        continue
    pts, seen = [S], {S}
    for T in pts:
        for g in gens:
            U = image(T,g)
            if U not in seen:
                seen.add(U)
                pts.append(U)
        if len(pts)>max(indices):
            break
    n = len(pts)
    if n not in indices:
        continue
    done.update(seen)
    f = tuple(sum(image(T,x)==T for T in pts) for x in reps)
    h = N//n
    assert sum(s*t for s,t in zip(sizes,f)) == N
    assert all(h*t % z == 0 for t,z in zip(f,cen))
    r, rem = divmod(sum(s*t*t for s,t in zip(sizes,f)), N)
    assert not rem
    actual.setdefault((n,f), (S,r))
    D = sum(s for s,t in zip(sizes,f) if t==0)
    print("ACTUAL seed(0-based), degree, rank, zero classes, D, delta, gap:",
          S,n,r,[i for i,t in enumerate(f) if not t],D,Fraction(D,N),325*D-89*N)

divs = [[k for k in range(1,m+1) if m%k==0] for m in orders]
def screen(n, rank=None, absent=frozenset()):
    h = N//n
    choices = chars[1:]
    counts = Counter()
    survivors = {}
    def visit(i, deg, norm, v, coeff):
        if deg == 0:
            if rank is not None and norm != rank:
                return
            counts["degree/rank"] += 1
            if min(v)<0 or any(t and (h%m or m in absent) for t,m in zip(v,orders)):
                return
            if any(h*t % z for t,z in zip(v,cen)):
                return
            counts["integral intersections"] += 1
            for j, ds in enumerate(divs):
                period = {}
                for k in ds:
                    t = v[powers[j][k]] - sum(t for d,t in period.items() if k%d==0)
                    if t<0 or t%k:
                        return
                    period[k] = t
            D = sum(s for s,t in zip(sizes,v) if not t)
            survivors[tuple(v)] = (D,coeff+(0,)*(len(choices)-i))
            return
        if i==len(choices) or choices[i][1][0]>deg:
            return
        s,u = choices[i]
        end = deg//u[0]
        if rank is not None:
            end = min(end, isqrt((rank-norm)//s))
        for m in range(end+1):
            visit(i+1,deg-m*u[0],norm+s*m*m,
                  [x+m*y for x,y in zip(v,u)],coeff+(m,))
    visit(0,n-1,1,[1]*C,())
    assert survivors, (n,rank,absent)
    vals = sorted({D for D,_ in survivors.values()})
    print("SCREEN degree, rank, absent orders, stage counts, survivors, min delta, min gap, strict:",
          n,rank,sorted(absent),dict(counts),len(survivors),
          Fraction(vals[0],N),325*vals[0]-89*N,sum(325*D<89*N for D,_ in survivors.values()))
    return survivors

for n in indices:
    wide = screen(n)  # Covers every subgroup of this index, without assuming its rank.
    for (m,f),(S,r) in actual.items():
        if m==n:
            absent = set(orders)-{o for o,t in zip(orders,f) if t}
            tight = screen(n,r,absent)
            assert f in wide and f in tight
            print("Matched actual constituent multiplicities (trivial omitted):",tight[f][1])
```
