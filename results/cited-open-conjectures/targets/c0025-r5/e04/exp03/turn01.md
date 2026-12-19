```python
from collections import Counter
from fractions import Fraction as F
from functools import cache
from math import prod

def divide(n, d):
    q, r = divmod(n, d)
    assert r == 0, (n, d)
    return q

# T=(a,r,e): polar rank 2a, radical dimension r. e=0 means
# Q is nonzero on the radical; otherwise e is the quotient's sign.
def dim(T):
    a, r, e = T
    return 2*a + r

def zeros(T):
    a, r, e = T
    return ((1 << (2*a+r)) + e*(1 << (a+r))) // 2

@cache
def gl(r):
    return prod((1 << r) - (1 << i) for i in range(r))

@cache
def sp(a):
    return (1 << (a*a)) * prod(4**i-1 for i in range(1, a+1))

@cache
def orth(T):
    a, r, e = T
    if e:
        return divide(sp(a), zeros((a, 0, e))) * gl(r) * 2**(2*a*r)
    return sp(a) * divide(gl(r), 2**r-1) * 2**(2*a*(r-1))

def hyperplanes(T):
    a, r, e = T
    h = Counter()
    if r:
        # The defining linear functional is nonzero on the radical.
        if e:
            h[a,r-1,e] += (2**r-1)*4**a
        else:
            h[a,r-1,0] += (2**r-2)*4**a
            for sign in (-1, 1):
                h[a,r-1,sign] += (4**a + sign*2**a)//2
    if a:
        # The functional vanishes on the radical: it is B(w,-) on
        # a nondegenerate complement, for a unique nonzero w.
        if e:
            z = zeros((a,0,e))
            h[a-1,r+1,e] += z-1
            h[a-1,r+1,0] += 4**a-z
        else:
            h[a-1,r+1,0] += 4**a-1
    assert sum(h.values()) == 2**dim(T)-1
    return +h

@cache
def subspaces(T):
    counts = Counter()
    for U, multiplicity in hyperplanes(T).items():
        for S, n in subspaces(U).items():
            counts[S] += multiplicity*n
    for S in counts:
        counts[S] = divide(counts[S], 2**(dim(T)-dim(S))-1)
    counts[T] = 1
    return counts

def fixed_types(m):
    V = (m,0,-1)
    H = orth(V)
    # Witt extension: the expected number of fixed copies of S
    # (fixed pointwise) is 1/|O(S)|.
    counts = {S: divide(H, orth(S)) for S in subspaces(V)}
    for T in sorted(counts, key=dim, reverse=True):
        n = counts[T]
        assert n >= 0
        if n:
            for S, multiplicity in subspaces(T).items():
                if S != T:
                    counts[S] -= n*multiplicity
    assert sum(counts.values()) == H and counts[V] == 1
    return +Counter(counts)

def direct_classes_3():
    def Q(x):
        return ((x & 3).bit_count() + (x & (x >> 1) & 21).bit_count()) % 2

    def B(x, y):
        return Q(x ^ y) ^ Q(x) ^ Q(y)

    identity = bytes(range(256))
    gen = [bytes(x ^ (v if B(x,v) else 0) for x in range(64)) + identity[64:]
           for v in range(64) if Q(v)]
    pool, todo = {identity}, [identity]
    while todo:
        g = todo.pop()
        for t in gen:
            u = g.translate(t)
            if u not in pool:
                pool.add(u)
                todo.append(u)
    assert len(pool) == orth((3,0,-1)) == 51840

    types, histogram = Counter(), Counter()
    classes = 0
    while pool:
        g = pool.pop()
        todo, size = [g], 1
        while todo:
            u = todo.pop()
            for t in gen:
                v = t.translate(u).translate(t)
                if v in pool:
                    pool.remove(v)
                    todo.append(v)
                    size += 1
        fixed = [x for x in range(64) if g[x] == x]
        rad = [x for x in fixed if all(not B(x,y) for y in fixed)]
        d, r = len(fixed).bit_length()-1, len(rad).bit_length()-1
        z = sum(Q(x) == 0 for x in fixed)
        e = (2*z > len(fixed)) - (2*z < len(fixed))
        T = ((d-r)//2, r, e)
        assert dim(T) == d and zeros(T) == z
        types[T] += size
        histogram[z] += size
        classes += 1
    print("m=3 H-classes:", classes, "fixed-minus-form counts (f,n_f):",
          sorted(histogram.items()), flush=True)
    return types

direct = direct_classes_3()
results = {}
for m in range(3,18):
    counts = fixed_types(m)
    if m == 3:
        assert counts == direct
    H, G = orth((m,0,-1)), sp(m)
    delta = 1 - sum(F(n, zeros(T)) for T,n in counts.items()) / H
    D = divide(delta.numerator * G, delta.denominator)
    margin = 325*D - 89*G
    results[m] = delta
    print("m", m, "delta", delta if m <= 5 or m == 17 else f"{float(delta):.15f}",
          "margin sign", (margin > 0) - (margin < 0), flush=True)
    if m in (3,17):
        print("degree", divide(G,H), "|G|", G, "D", D, "325D-89|G|", margin)
print("minimum tested:", min(results, key=results.get), min(results.values()))
print("successive difference signs:",
      [(results[m] > results[m-1]) - (results[m] < results[m-1]) for m in range(4,18)])

# Uniform lower certificate for the same action, m>=7. Condition on
# Dickson parity dim Fix(h) == dim S (mod 2). For dim U<=6 the
# pointwise stabilizer of U meets both parities (a transvection along
# a nonsingular vector in U^perp), so its embedding moment is unchanged.
# For a copy of S in Fix(h), x=2^codimension takes values 1,4,16,...
# P(x) below is <= the indicator x=1 on this support.
def gauss(n,k):
    return divide(prod(2**n-2**i for i in range(k)), gl(k)) if k <= n else 0

coeff = []
for n in range(4):
    p = prod(F(4**j - 2**n, 4**j-1) for j in (1,2,3))
    coeff.append(p - sum(c*gauss(n,k) for k,c in enumerate(coeff)))
small = [U for U in subspaces((7,0,-1)) if dim(U) <= 6]
floor = F(0)
for S in small:
    if dim(S) > 3:
        continue
    lower = sum(coeff[dim(U)-dim(S)] * F(subspaces(U)[S], orth(U))
                for U in small if 0 <= dim(U)-dim(S) <= 3) / 2
    floor += (1-F(1,zeros(S)))*max(0,lower)
print("parity polynomial coefficients:", coeff)
print("all m>=7 lower bound:", floor, "excess over target:", floor-F(89,325))
```
