```python
from collections import defaultdict, Counter
from fractions import Fraction
from functools import lru_cache
from math import gcd, isqrt, prod
from sympy import divisors

# Rebuild a factored catalogue offline. Every primitive triple with N <= R
# partitions the primes of N into either three supports, or two if a = 1.
R, C = 100_000, 10**30
spf = list(range(R + 1))
for p in range(2, isqrt(R) + 1):
    if spf[p] == p:
        for i in range(p*p, R + 1, p):
            if spf[i] == i:
                spf[i] = p

def partitions(ps):
    groups = []
    def visit(i):
        if i == len(ps):
            if len(groups) >= 2:
                yield ([()] if len(groups) == 2 else []) + [tuple(g) for g in groups]
            return
        for g in groups:
            g.append(ps[i])
            yield from visit(i+1)
            g.pop()
        if len(groups) < 3:
            groups.append([ps[i]])
            yield from visit(i+1)
            groups.pop()
    yield from visit(0)

@lru_cache(4096)
def values(S):
    v = [1]
    for p in S:
        w = []
        for t in v:
            t *= p
            while t <= C:
                w.append(t)
                t *= p
        v = w
    return tuple(v)

@lru_cache(256)
def value_set(S):
    return frozenset(values(S))

def supported(z, S, r):
    # The residue join has already guaranteed r | z.
    if len(S) <= 2:
        return z in value_set(S)
    z //= r
    for p in S:
        while z % p == 0:
            z //= p
    return z == 1

rows = {}
def record(x, y, z, X, Y, Z, N):
    (a, A), (b, B), (c, D) = sorted(((x, X), (y, Y), (z, Z)))
    assert a < b and a+b == c and gcd(a, b) == 1 and c*c > N**3
    assert (a, b, c) not in rows and c <= C
    rows[a,b,c] = (N,A,B,D)

nrad = npart = 0
for N in range(6, R+1, 4):  # squarefree even N is 2 mod 4
    m, ps = N, []
    while m > 1:
        p = spf[m]
        m //= p
        if m % p == 0:
            break
        ps.append(p)
    else:
        nrad += 1
        lo = isqrt(N**3) + 1
        for groups in partitions(ps):
            npart += 1
            X, Y, Z = sorted(groups, key=lambda S: (len(S), -prod(S)))
            r = prod(Z)
            buckets = defaultdict(list)
            for y in values(Y):
                buckets[y % r].append(y)
            for x in values(X):
                for y in buckets.get((-x) % r, ()):
                    z = x + y
                    if lo <= z <= C and supported(z, Z, r):
                        record(x,y,z,X,Y,Z,N)
                for y in buckets.get(x % r, ()):
                    z = abs(x-y)
                    if z and max(x,y) >= lo and supported(z, Z, r):
                        record(x,y,z,X,Y,Z,N)

def factor(n, support):
    F = {}
    for p in support:
        e = 0
        while n % p == 0:
            e += 1
            n //= p
        assert e
        F[p] = e
    assert n == 1
    return F

stats, eligible, hits = Counter(), [], []
for (a,b,c), (N,A,B,D) in sorted(rows.items()):
    stats["quality"] += 1
    if b*b <= N**3:
        continue
    stats["radical_filter"] += 1
    for T,S,U,V in [(b,B,c,D), (c,D,b,B)]:
        Ft, Fu = factor(T,S), factor(U,V)
        for s in map(int, divisors(gcd(*Ft.values()))):
            if s < 4:
                continue
            stats["power_orientations_degrees"] += 1
            p = prod(l**(e//s) for l,e in Ft.items())
            q = prod(l**(e//s) for l,e in Fu.items())
            k = U // q**s
            if q == 1 or k == 1:
                stats["q=1" if q == 1 else "k=1"] += 1
                continue
            P = a*p*k*q
            assert p**s == T and k*q**s == U and gcd(p,k*q) == 1
            assert P % N == 0 and any(e % s for e in Fu.values())
            ratio = Fraction(b*b, P**3)
            eligible.append((ratio,(a,b,c),(s,p,q,k),N,P))
            if b*b > P**3:
                L,K,H = (2*p*q-1)**s, k*(2*q*q)**s, (2*p*q+1)**s
                assert L < K < H
                hits.append((a,b,c,s,p,q,k,N,P,b*b-P**3,L,K,H))

control = (Fraction(4782969,10609624), (2,6436341,6436343), (5,23,9,109), 15042,45126)
assert control in eligible
print("R,C,radicals,partitions:", R,C,nrad,npart)
print("filter counts:", dict(stats), "eligible:", len(eligible), "hits:", hits)
print("eligible in decreasing b²/P³ (first 20):", sorted(eligible,reverse=True)[:20])
print("quality catalogue counts by decimal digits of c:",
      sorted(Counter(len(str(c)) for a,b,c in rows).items()))
print("complete height implied by radical cap:", isqrt(R**3))
```
