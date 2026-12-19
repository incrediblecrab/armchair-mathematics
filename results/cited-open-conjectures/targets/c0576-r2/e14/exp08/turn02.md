```python
from itertools import permutations, combinations, product
from collections import Counter
from fractions import Fraction as Fr
from functools import lru_cache
from math import lcm

E = 4095
v = [1 << i for i in range(6)] + [63 ^ (1 << i) for i in range(6)]
def sub(A, B):
    return A & B == A
cl, rk = [], []
for S in range(E + 1):
    span = {0}
    for i, x in enumerate(v):
        if S >> i & 1 and x not in span:
            span |= {y ^ x for y in span}
    cl.append(sum(1 << i for i, x in enumerate(v) if x in span))
    rk.append(len(span).bit_length() - 1)
flats = sorted(set(cl))
hyp = [H for H in flats if rk[H] == 5]
P = cl[3]
marks = (cl[15], cl[51], cl[1283], cl[2563])
assert marks == (15, 51, 1283, 2563)
group = []
for a in permutations(range(2)):
    for b in permutations(range(2, 6)):
        perm = a + b
        for f in range(0, 64, 4):
            if f.bit_count() % 2:
                continue
            im = [1 << (perm[i % 6] + 6 * ((i // 6) ^ (f >> (i % 6) & 1)))
                  for i in range(12)]
            def image(S):
                return sum(im[i] for i in range(12) if S >> i & 1)
            if {image(F) for F in marks} == set(marks):
                group.append({H: image(H) for H in hyp})
def canonical(row):
    return min(tuple(sorted((g[H], s) for H, s in row)) for g in group)
rows = Counter()
for H in hyp:
    for s in (1, 2):
        rows[canonical(((H,s),))] += 1
for H,K in combinations(hyp,2):
    for s,u in product((1,2), repeat=2):
        rows[canonical(((H,s),(K,u)))] += 1

# A positive edit cannot hurt an interval with proper top: it can
# only increase its budget. With top E only strict subflats A of an
# edited hyperplane need checking (the rank-one interval [H,E] is free).
# In [A,E] use nonnegative element masses: masses can be pooled
# within each atom of M/A, whose required total is nonnegative.
z = {A: sum(sub(F,A) for F in marks) for A in flats}
p = {A: int(sub(P,A)) for A in flats}
below = {H: {A for A in flats if A != H and sub(A,H)} for H in hyp}
basic = {}
for A in flats:
    if rk[A] > 4:
        continue
    js = {cl[A | S] for S in (P,) + marks} - {A,E}
    basic[A] = {G:(z[G]-z[A],p[G]-p[A]) for G in js}

# For each intermediate demand d_j, the dual multiplier y_j is
# nonnegative. Each element i imposes sum_{j:i in G_j\A} y_j <= 1.
# On a positive support, only inclusion-maximal element masks can be
# tight. Enumerate all possible full-rank sets of tight constraints.
def maximal(masks):
    return tuple(sorted(x for x in masks if x and
                        not any(x != y and sub(x,y) for y in masks)))
@lru_cache(None)
def positive_solution(matrix, k):
    a = [[Fr((r >> j) & 1) for j in range(k)] + [Fr(1)] for r in matrix]
    for j in range(k):
        pivot = next((i for i in range(j,k) if a[i][j]), None)
        if pivot is None:
            return None
        a[j],a[pivot] = a[pivot],a[j]
        c = a[j][j]
        a[j] = [x/c for x in a[j]]
        for i in range(k):
            if i != j and a[i][j]:
                c = a[i][j]
                a[i] = [x-c*y for x,y in zip(a[i],a[j])]
    x = [r[-1] for r in a]
    if min(x) <= 0:
        return None
    den = lcm(*(q.denominator for q in x))
    return tuple(int(q*den) for q in x), den

@lru_cache(None)
def vertices(m, caps):
    out = {((0,)*m, 1)}
    for k in range(1,m+1):
        for jj in combinations(range(m), k):
            cs = maximal({sum(((r >> j) & 1) << i for i,j in enumerate(jj))
                          for r in caps})
            for mat in combinations(cs, k):
                sol = positive_solution(mat,k)
                if sol is None:
                    continue
                x,den = sol
                if any(sum(x[i] for i in range(k) if r >> i & 1) > den for r in cs):
                    continue
                w = [0]*m
                for i,j in enumerate(jj):
                    w[j] = x[i]
                out.add((tuple(w), den))
    return sorted(out)

@lru_cache(None)
def project(ds, caps, budget, slope):
    lo = Fr(0)
    for w, den in vertices(len(ds),caps):
        c = den*budget - sum(x*d for x,(d,pd) in zip(w,ds))
        k = den*slope - sum(x*pd for x,(d,pd) in zip(w,ds))
        assert k >= 0  # the pencil alone has an interval witness
        if not k:
            if c < 0:
                return None, (w,den,c,k)
        elif c < 0 and Fr(-c,k) > lo:
            lo = Fr(-c,k)
    return lo, None

def interval(A,row):
    req = basic[A].copy()
    for H,s in row:
        if sub(A,H):
            req[H] = z[H]-z[A]+s, p[H]-p[A]
    Gs = tuple(sorted(req, key=lambda G:(req[G],G)))
    caps = maximal({sum(1 << j for j,G in enumerate(Gs) if G & bit)
                    for i in range(12) if not A & (bit := 1 << i)})
    ds = tuple(req[G] for G in Gs)
    val, cert = project(ds, caps, 4-z[A], 1-p[A])
    return val, (A,Gs,ds,cert)

def affine(row):
    # Independently enumerated Chow and LLPP endpoint corrections in turn 1;
    # report feasible minima and the smallest volume on the projected rays.
    D = {(0,0,1):(-1,0),(0,0,2):(-32,0),
         (1,0,1):(-1,-5),(1,0,2):(-32,-80),
         (1,1,1):(-26,-55),(1,1,2):(-232,-360)}
    a,b = 960,1020
    for H,s in row:
        x,y = D[p[H],z[H],s]
        a += x
        b += y
    return a,b

by_orbit, by_label, examples = Counter(), Counter(), {}
minV = None
for row, weight in rows.items():
    As = sorted(set.union(*(below[H] for H,s in row)),
                key=lambda A:(-p[A],-rk[A],A))
    bound, attaining = Fr(0), None
    for A in As:
        b, info = interval(A,row)
        if b is None:
            bound, attaining = None, info
            break
        if b > bound:
            bound, attaining = b, info
    key = "empty" if bound is None else str(bound)
    by_orbit[key] += 1
    by_label[key] += weight
    examples.setdefault(key,(row,attaining))
    if bound is not None:
        a,b = affine(row)
        n = -(-bound.numerator // bound.denominator)
        assert b > 0
        V = a+b*n
        if minV is None or V < minV[0]:
            minV = V,row,n,(a,b)
print("exact nef projection (key = empty or lower endpoint; no upper endpoint)")
print("orbits:", sorted(by_orbit.items()))
print("labelled:", sorted(by_label.items()))
print("minimum integral nef volume:", minV)
print("example by endpoint:", sorted(examples.items()))
print("distinct reduced interval LPs:", project.cache_info().currsize,
      "dual polytope types:", vertices.cache_info().currsize)
```
