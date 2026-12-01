```python
from functools import cache
from itertools import product
from math import comb, gcd
from collections import Counter

@cache
def gaussian(n, k, q):
    if k < 0 or k > n:
        return 0
    if k == 0 or k == n:
        return 1
    return gaussian(n-1, k-1, q) + q**k * gaussian(n-1, k, q)

@cache
def points(h, s):
    return (s**h - 1) // (s - 1)

@cache
def spanning(h, k, s):
    if k < h or k > points(h, s):
        return 0
    return sum(gaussian(h, j, s) * (-1)**(h-j) * s**comb(h-j, 2)
               * comb(points(j, s), k) for j in range(h+1))

@cache
def subsets(f, k, lo, s):
    if lo <= 0:
        return comb(points(f, s), k)
    return sum(gaussian(f, h, s) * spanning(h, k, s)
               for h in range(lo, min(f, k)+1))

def rows(R):
    return [[0]*(l//2+1) for l in range(R)]

def add(row, p, n):
    for j, c in enumerate(p):
        row[j] += n*c

# S[l] is the sum of the gamma polynomials of J_{0,w} over rank-l flats.
# G[r] = sum_{l<r} S[l] (-1)^(r-l-1) V_{r-l-1},
# where V_d is the gamma polynomial of 1+x+...+x^d.
def truncations(S):
    gs = [()]
    for l, row in enumerate(S):
        p = row.copy()
        for j, c in enumerate(gs[l]):
            p[j] -= c
        if l:
            for j, c in enumerate(gs[l-1]):
                p[j+1] -= c
        gs.append(tuple(p))
    return gs

def inverse_entry(gs):
    R = len(gs)-1
    p = [0]*(R//2+1)
    add(p, gs[R], 1)
    for j, c in enumerate(gs[R-1]):
        p[j+1] += c
    return tuple(p)

@cache
def mixed(i, k, q):
    if i+k == 0:
        return (1,)
    S = rows(i+k)
    for u in range(i+1):
        for v in range(k+1):
            if (u, v) != (i, k):
                add(S[u+v], mixed(u, v, q), gaussian(i, u, q)*comb(k, v))
    return inverse_entry(truncations(S))

def free_product(a, q, b, s):
    upper = []
    for f in range(b+1):
        S = rows(a+f)
        for j, p in enumerate(upper):
            add(S[a+j], p, gaussian(f, j, s))
        for i in range(a):
            ax = gaussian(a, i, q)
            for k in range(min(points(f, s), a+f-1-i)+1):
                n = subsets(f, k, i+k-a+1, s)
                if n:
                    add(S[i+k], mixed(i, k, q), ax*n)
        gs = truncations(S)
        if f == b:
            return gs
        upper.append(inverse_entry(gs))

# Independent small-instance reconstruction: enumerate subsets, test closure
# by adding each missing point, and solve WH*=Z(-x) in ordinary x coefficients.
def direct(left, right, r):
    def rank_table(kind):
        if kind == "line4":
            return [min(2, m.bit_count()) for m in range(32)]
        out = []
        for m in range(128):
            span = {0}
            for h in range(7):
                if m >> h & 1:
                    span |= {z ^ (h+1) for z in span}
            out.append(len(span).bit_length()-1)
        return out
    A, B = rank_table(left), rank_table(right)
    bits = len(A).bit_length()-1
    ranks = [min(r, A[u]+v.bit_count(), A[-1]+B[v])
             for v in range(len(B)) for u in range(len(A))]
    E = len(ranks)-1
    flats = []
    for m, k in enumerate(ranks):
        z = E ^ m
        while z:
            bit = z & -z
            if ranks[m|bit] == k:
                break
            z -= bit
        else:
            flats.append((k, m))
    H = {}
    for k, m in sorted(flats, reverse=True):
        if m == E:
            H[m] = (1,)
            continue
        d = r-k
        p = [0]*(d+1)
        p[d] = (-1)**d
        for n, h in H.items():
            if m & n == m:
                e = ranks[n]-k
                sign = (-1)**e
                for j, c in enumerate(h):
                    for z in range(e+1):
                        p[j+z] -= sign*c
        assert p[-1] == 0
        H[m] = tuple(p[:-1])
    return len(flats), H[0]

def expand(g, r):
    p = [0]*r
    for j, c in enumerate(g):
        for h in range(r-2*j):
            p[j+h] += c*comb(r-1-2*j, h)
    return tuple(p)

def primitive(p):
    while p and not p[-1]:
        p.pop()
    if not p:
        return []
    d = gcd(*p)
    return [c//d for c in p]

def negrem(p, q):
    r = list(p)
    while len(r) >= len(q):
        h = len(r)-len(q)
        d = gcd(r[-1], q[-1])
        a = abs(q[-1])//d
        b = (r[-1]//d) * (1 if q[-1] > 0 else -1)
        r = [a*c for c in r]
        for j, c in enumerate(q):
            r[h+j] -= b*c
        r = primitive(r)
    return [-c for c in r]

def sturm(g):
    p = primitive(list(g))
    seq = [p]
    if len(p) > 1:
        seq.append(primitive([j*p[j] for j in range(1, len(p))]))
        while len(seq[-1]) > 1:
            rem = negrem(seq[-2], seq[-1])
            if not rem:
                break
            seq.append(rem)
    if len(seq[-1]) > 1:
        divisor = seq[-1]
        r = p.copy()
        quotient = [0]*(len(p)-len(divisor)+1)
        for h in reversed(range(len(quotient))):
            c, rem = divmod(r[h+len(divisor)-1], divisor[-1])
            assert rem == 0
            quotient[h] = c
            for j, v in enumerate(divisor):
                r[h+j] -= c*v
        assert not any(r)
        return sturm(quotient)
    def variations(values):
        signs = [v > 0 for v in values if v]
        return sum(a != b for a, b in zip(signs, signs[1:]))
    minus = variations([p[-1]*(-1)**(len(p)-1) for p in seq])
    zero = variations([p[0] for p in seq])
    return len(p)-1, minus, zero

assert sturm((4,4,1)) == (1,1,0)  # repeated negative root
assert sturm((1,0,1))[1:] == (1,1)
for a, q, b, s, left, right in [
    (3,2,2,4,"fano","line4"), (2,4,3,2,"line4","fano"),
    (3,2,3,2,"fano","fano")
]:
    gs = free_product(a,q,b,s)
    for r in range(5, a+b+1):
        n, h = direct(left, right, r)
        assert h == expand(gs[r], r)
        print("rank-formula check (a,q,b,s,r), flats, gamma, Sturm:",
              (a,q,b,s,r), n, gs[r], sturm(gs[r]), flush=True)

fields = (2,3,4,8,16,64,256,65536)
tally, simple, kurtz = Counter(), Counter(), Counter()
best = {}
for a, b, q, s in product(range(2,9), range(2,9), fields, fields):
    if a+b < 5:
        continue
    gs = free_product(a,q,b,s)
    for r in range(5,a+b+1):
        g = gs[r]
        key = (a,q,b,s,r)
        assert g[0] > 0 and g[-1] > 0
        deg, vminus, vzero = sturm(g)
        if vminus-vzero != deg:
            print("CANDIDATE", key, "gamma", g, "squarefree degree and variations",
                  (deg,vminus,vzero), flush=True)
            raise SystemExit
        tally[r] += 1
        simple[r] += (deg == (r-1)//2)
        kurtz[r] += all(g[i]**2 > 4*g[i-1]*g[i+1] for i in range(1,len(g)-1))
        for i in range(1,len(g)-1):
            n, d = g[i]**2, 4*g[i-1]*g[i+1]
            if r not in best or n*best[r][1] < d*best[r][0]:
                best[r] = (n,d,key,i)
print("fields:", fields, "ordered ranks 2..8; total truncation tests:", sum(tally.values()))
print("r, tested, simple, passing strict Kurtz, floor(1024*min gamma_i^2/(4 prev next)), minimizer, i")
for r in sorted(tally):
    n,d,key,i = best[r]
    print(r,tally[r],simple[r],kurtz[r],1024*n//d,key,i)
```
