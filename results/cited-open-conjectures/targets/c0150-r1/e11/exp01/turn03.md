```python
from bisect import bisect_right
from collections import Counter, defaultdict
from fractions import Fraction
from functools import cache
from math import comb
import sympy as sp

# Remaining case: A and B are different rootings of the same free tree T.
# Cancel the common factor S_T in the product test. At r=5a-k>4a,
# only the term forcing equality on all four chain edges can have a pole.
# Its scaled difference is, up to sign, [u^k] R_v^2 R_w^2 (R_v-R_w),
# where R_v(u)=(-1)^(a-1) u^a B_(T,v)(1/u) has constant term 1.
x, K = 16, 9
q = sp.symbols("q")
D = [1]
for j in range(1, K+1):
    D.append(D[-1]*(1-x**j))

def mul(f, g, cap):
    h = [0]*(min(cap, len(f)+len(g)-2)+1)
    for i, v in enumerate(f[:len(h)]):
        if v:
            for j, w in enumerate(g[:len(h)-i]):
                if w:
                    h[i+j] += v*w
    return h

size, kids, bysize = [], [], {}
def forests(rem, cap, first=0):
    if not rem:
        yield ()
        return
    for i in range(first, bisect_right(size, min(rem, cap))):
        for rest in forests(rem-size[i], cap, i):
            yield (i,)+rest

factor, transfer = [], []
for s in range(1, K+1):
    begin = len(size)
    for ids in list(forests(s-1, s-1)):
        R = [1]
        for j in ids:
            R = mul(R, factor[j], s-1)
        S = (-1)**(s-1)*sum(Fraction(c, 1-x**(s-i)) for i,c in enumerate(R))
        Z = (-1)**s*S
        factor.append(R+[Z])
        # F_U=(R_U+(-1)^s S_U u^s)/R_U. Crossing from the centroid
        # toward U divides R by F_U and multiplies by F_(T-U).
        # For k<a/2 the latter is 1 through degree k.
        inv = [1]
        for k in range(1, K-s+1):
            inv.append(-sum(R[j]*inv[k-j] for j in range(1,min(k,len(R)-1)+1)))
        transfer.append([1]+[0]*(s-1)+[Z*c for c in inv])
        size.append(s)
        kids.append(ids)
    bysize[s] = range(begin, len(size))

unit = (1,)+(0,)*K
@cache
def down(i):
    out = [tuple(transfer[i])]
    for j in sorted(set(kids[i])):
        out.extend(tuple(mul(transfer[i], h, K)) for h in down(j))
    return tuple(out)

def clear(h):
    c = tuple(Fraction(v*den) for v,den in zip(h,D))
    assert len(c) == K+1 and all(v.denominator == 1 for v in c)
    return tuple(map(int,c))

# The product H of F_U along a root path has R_v = R_center/H modulo
# u^(k+1), k<a/2. If two H's first differ at degree k at x=16, the
# 5-block numerator coefficient there equals +/- their difference at 16.
# D_k clears all its denominators: each forest complement has size k,
# and products of D_i for indices totaling k divide D_k.
unit = clear(unit)
paths = [tuple(clear(h) for h in down(i)) for i in range(len(size))]

@cache
def cyclovalue(r):
    return int(sp.Poly(sp.cyclotomic_poly(r,q),q).eval(x))

total_pairs = total_left = total_free = 0
for a in range(2,20):
    cap = (a-1)//2
    pool = {unit}
    for i in range(bisect_right(size,cap)):
        pool.update(paths[i])

    # Exact check that every split at a first differing coefficient in
    # this pool survives reduction modulo the relevant cyclotomic value.
    bad = []
    for k in range(1, cap+1):
        m = cyclovalue(5*a-k)
        seen = {}
        for h in pool:
            key = h[:k], h[k] % m
            if key in seen and seen[key] != h[k]:
                bad.append((k, seen[key], h[k]))
            seen[key] = h[k]
    print("order",a,"ambiguous modular prefix splits",len(bad),flush=True)
    if bad:
        print("first ambiguous split",bad[0])
        break

    profile_id = {h:i for i,h in enumerate(sorted({h[:cap+1] for h in pool}))}
    center = profile_id[unit[:cap+1]]
    branch = [tuple(profile_id[h[:cap+1]] for h in paths[i])
              for i in range(bisect_right(size,cap))]
    @cache
    def slots(ids):
        return (center,)+tuple(v for i in sorted(set(ids)) for v in branch[i])
    def populations():
        for ids in forests(a-1,cap):
            yield slots(ids), False
        if not a%2:
            halves = bysize[a//2]
            for i in halves:
                left = slots(kids[i])
                for j in range(i,halves.stop):
                    # Isomorphic halves are exchanged by an automorphism.
                    yield left if i == j else left+slots(kids[j]), True

    count = pairs = unires = bires = trees_with_ties = 0
    for loc, bicenter in populations():
        count += 1
        pairs += comb(len(loc),2)
        if len(set(loc)) < len(loc):
            trees_with_ties += 1
            t = sum(v*(v-1)//2 for v in Counter(loc).values())
            if bicenter:
                bires += t
            else:
                unires += t
    slots.cache_clear()
    total_free += count
    total_pairs += pairs
    total_left += unires+bires
    print("free, inequivalent-root pairs, separated by high poles,",
          "unresolved unicenter/bicenter, trees with unresolved pairs:",
          count,pairs,pairs-unires-bires,unires,bires,trees_with_ties,flush=True)
else:
    print("TOTAL free, distinct-root pairs, high-pole separated, unresolved:",
          total_free,total_pairs,total_pairs-total_left,total_left)
```
