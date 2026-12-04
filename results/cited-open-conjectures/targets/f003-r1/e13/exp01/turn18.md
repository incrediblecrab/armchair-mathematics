```python
from collections import Counter
from fractions import Fraction
from functools import cache
from itertools import combinations
from math import factorial, gcd, lcm, prod

# Fi23 contains S12. For a fixed h in a cyclic overgroup in S12,
# every local pair c^{-1}c'=h is also an ambient pair. Keep the local
# counts separate: Fi23 fusion can increase them, never decrease them.
n = 12
N = factorial(n)

def partitions(m, cap):
    if not m:
        yield ()
    for j in range(min(m, cap), 0, -1):
        for p in partitions(m-j, j):
            yield (j,) + p

classes = list(partitions(n, n))
identity = (1,)*n
def label(c):
    return ".".join(str(i) for i in c if i > 1) or "1"

def centralizer(c):
    return prod(i**j * factorial(j) for i,j in Counter(c).items())

@cache
def powers(c):
    return tuple(tuple(sorted((i//gcd(i,b) for i in c
                               for _ in range(gcd(i,b))), reverse=True))
                 for b in range(lcm(*c)))

sizes = {c:N//centralizer(c) for c in classes}
assert sum(sizes.values()) == N

# Murnaghan-Nakayama in beta-set coordinates. Moving a bead left by t
# removes a t-rim hook; the number of crossed beads is its leg length.
@cache
def mn(beta, cycles):
    if not cycles:
        assert beta == tuple(range(n))
        return 1
    t, rest = cycles[0], cycles[1:]
    total = 0
    for v in beta:
        u = v-t
        if u < 0 or u in beta:
            continue
        moved = tuple(sorted((u if j==v else j) for j in beta))
        total += (-1)**sum(u<j<v for j in beta) * mn(moved, rest)
    return total

def beta(lam):
    return tuple(sorted(n-i-1+a for i,a in enumerate(lam+(0,)*(n-len(lam)))))

cols = {c:tuple(mn(beta(lam),c) for lam in classes) for c in classes}
for i,c in enumerate(classes):
    assert all(sum(x*y for x,y in zip(cols[c],cols[d])) ==
               (centralizer(c) if c==d else 0) for d in classes[:i+1])

@cache
def k(c,h):
    q = Fraction(sizes[c]**2,N)*sum(
        Fraction(x*x*y,deg) for deg,x,y in zip(cols[identity],cols[c],cols[h]))
    assert q.denominator == 1 and 0 <= q <= sizes[c]
    return int(q)

def representative(c):
    x = []
    for m in c:
        i = len(x)
        x.extend(list(range(i+1,i+m)) + [i])
    return x

def cycle_type(x):
    seen = set()
    parts = []
    for i in range(n):
        if i not in seen:
            j,m = i,0
            while j not in seen:
                seen.add(j)
                j,m = x[j],m+1
            parts.append(m)
    return tuple(sorted(parts,reverse=True))

@cache
def matchings(points):
    if not points:
        return ((),)
    i = points[0]
    return tuple(((i,j),)+tail
                 for j in points[1:]
                 for tail in matchings(tuple(v for v in points if v not in (i,j))))

@cache
def involutions(h):
    m = h.count(2)
    assert h == (2,)*m+(1,)*(n-2*m) and m
    out = []
    for supp in combinations(range(n),2*m):
        for pairs in matchings(supp):
            y = list(range(n))
            for i,j in pairs:
                y[i],y[j] = j,i
            out.append(bytes(y))
    assert len(out) == sizes[h]
    return out

hits_by_order = Counter()
print("Fi23 subgroup S12; labels omit fixed points. k_S12 is a lower bound, not k_Fi23.")
for c in sorted(classes,key=lambda v:(len(powers(v)),v)):
    m = len(powers(c))
    rem = m
    for p in (2,3):
        while rem%p == 0:
            rem //= p
    if m%6 or rem!=1:
        continue
    roots = [(d,powers(d).index(c)) for d in [c]+[v for v in classes if v!=c]
             if c in powers(d)]
    targets = {}
    for d,a in roots:
        for b,h in enumerate(powers(d)[1:],1):
            targets.setdefault(h,(d,a,b))
    # Prefer an involution in <s> so that the full local coefficient
    # can also be checked without any character values.
    preferred = powers(c)[m//2]
    candidates = sorted(targets,key=lambda h:(h!=preferred,len(powers(h)),sizes[h],h))
    assert k(c,identity)==sizes[c]
    for h in candidates:
        v = k(c,h)
        if len(powers(h))==2:
            s = representative(c)
            fixed_s_hits = sum(cycle_type([s[j] for j in y])==c for y in involutions(h))
            assert sizes[c]*fixed_s_hits == sizes[h]*v
        if v:
            d,a,b = targets[h]
            assert powers(d)[a]==c and powers(d)[b]==h
            print("LOCAL",("S12",label(c),label(d),a,b,label(h),v),
                  "order",m,"roots",[(label(z),j) for z,j in roots],
                  "distinct cyclic targets",len(targets))
            hits_by_order[m]+=1
            break
    else:
        raise AssertionError(("all targets zero",c))
print("Local classes with certified Fi23 collisions by order:",sorted(hits_by_order.items()))
print("Different S12 classes have not been assumed distinct in Fi23.")
```
