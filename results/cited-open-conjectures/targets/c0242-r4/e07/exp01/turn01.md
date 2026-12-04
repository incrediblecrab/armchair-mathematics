```python
from itertools import combinations
from functools import lru_cache
from math import comb, prod

PRIMES = (43, 47, 53, 59)
LIMIT = 40

def patterns(W):
    for odd in (range(5) if W % 2 else (-1,)):
        base = tuple(1 if i == odd else 2 for i in range(5))
        t = (W - sum(base)) // 2
        if t < 0:
            continue
        for bars in combinations(range(t + 4), 4):
            cuts = (-1,) + bars + (t + 4,)
            g = tuple(base[i] + 2*(cuts[i+1]-cuts[i]-1) for i in range(5))
            if g <= g[::-1]:
                yield (0,) + tuple(sum(g[:i]) for i in range(1, 6))

import numpy as np

@lru_cache(None)
def factors(p, l, r):
    k = np.arange(p, dtype=np.int64)
    d, h = np.ones_like(k), np.ones_like(k)
    for j in range(l, r):
        d = d * (k+j+1) % p
        h = h * (k-j) % p
    return d, h

def sieve(s, J, p):
    # a=A, b=N-A. The six J_i*C(N,a+s_i) must be affine.
    # Normalize its two rational coefficients p-adically to a nonzero
    # pair mod p. The five adjacent recurrences must then have rank <=1.
    def row(i, a, b):
        l, r = s[i:i+2]
        d, h = factors(p, l, r)
        x = (J[i] % p)*d[a]
        y = (J[i+1] % p)*h[b]
        return (x-y) % p, (r*x-l*y) % p
    v = np.arange(p, dtype=np.int64)
    U, V = row(0, v[:, None], v[None, :])
    X, Y = row(4, v[:, None], v[None, :])
    a, b = np.nonzero((U*Y - V*X) % p == 0)
    u, v = U[a,b], V[a,b]
    z = (u == 0) & (v == 0)
    u[z], v[z] = X[a[z],b[z]], Y[a[z],b[z]]
    # Disjoint end gaps cannot both contain a zero denominator factor.
    assert not np.any((u == 0) & (v == 0))
    for i in (2, 1, 3):
        x, y = row(i, a, b)
        ok = (u*y - v*x) % p == 0
        a, b, u, v = a[ok], b[ok], u[ok], v[ok]
        if not len(a):
            break
    return list(zip(map(int,a), map(int,b)))

def mul(I, J):
    a,b = I
    c,d = J
    if a >= 0 and c >= 0:
        return a*c, b*d
    t = (a*c, a*d, b*c, b*d)
    return min(t), max(t)

def strip(s):
    # Bounds are integers after scaling each linear factor by L.
    # The box is 0 <= u <= 1/L, lo/L <= v <= hi/L.
    W = s[-1]
    coeff = [[(-1)**(i+k)*k**j for i,k in enumerate(s)] for j in range(4)]
    def excludes(L, lo, hi):
        pref = [(1,1)]
        for k in range(W):
            pref.append(mul(pref[-1], (L-hi-k, L-lo)))
        suff = [(1,1)]*(W+1)
        for k in range(W,0,-1):
            suff[k-1] = mul(suff[k], (lo, hi+k))
        weights = [mul(pref[k], suff[k]) for k in s]
        for c in coeff:
            low = sum(x*(a if x>=0 else b) for x,(a,b) in zip(c,weights))
            high = sum(x*(b if x>=0 else a) for x,(a,b) in zip(c,weights))
            if low > 0 or high < 0:
                return True
        return False
    L = 64
    while True:
        stack = [(0,L)]
        while stack:
            lo,hi = stack.pop()
            if excludes(L,lo,hi):
                continue
            if hi-lo == 1:
                break
            mid = (lo+hi)//2
            stack.extend(((lo,mid),(mid,hi)))
        else:
            return L
        L *= 2

def finish(s, residues, L):
    classes = [(0,0)]
    m = 1
    for p, roots in sorted(residues, key=lambda x:len(x[1])):
        inv = pow(m,-1,p)
        nxt = []
        for a,b in classes:
            for x,y in roots:
                aa = a + m*((x-a)*inv % p)
                bb = b + m*((y-b)*inv % p)
                if aa+bb < L:
                    nxt.append((aa,bb))
        classes, m = nxt, m*p
        if m >= L or not classes:
            break
    tested = 0
    for x,y in classes:
        for a in range(x,L,m):
            for b in range(y,L-a,m):
                if b < s[-1]:
                    continue
                N = a+b
                tested += 1
                w = [(-1)**(i+k)*comb(N,a+k) for i,k in enumerate(s)]
                if any(sum(z*k**j for z,k in zip(w,s)) for j in range(4)):
                    continue
                n = N+1
                support = [k for k in range(n+1) if sum(a+t<k for t in s)%2]
                M = [sum((-1)**k*comb(n,k)*(2*k-n)**j for k in support)
                     for j in range(4)]
                assert M == [0]*4
                print("HIT", n, "cuts", [a+t for t in s], "support", support,
                      "full moments", M, flush=True)
    return tested

total = [0]*7
largest_L = 0
for W in range(9,LIMIT+1):
    stats = [0]*7  # patterns, rejected at each prime, strip finishes, finite margins tested
    for s in patterns(W):
        stats[0] += 1
        J = [(-1)**k*abs(prod(k-t for t in s if t != k)) for k in s]
        residues = []
        for idx,p in enumerate(PRIMES,1):
            roots = sieve(s,J,p)
            if W <= 10 and idx == 1:
                got = set(roots)
                for N in range(W,p):
                    for a in range(N-W+1):
                        z = [(-1)**(i+k)*comb(N,a+k) for i,k in enumerate(s)]
                        direct = all(sum(v*k**j for k,v in zip(s,z))%p == 0
                                     for j in range(4))
                        assert direct == ((a,N-a) in got)
            if not roots:
                stats[idx] += 1
                break
            residues.append((p,roots))
        else:
            L = strip(s)
            largest_L = max(largest_L,L)
            stats[5] += 1
            stats[6] += finish(s,residues,L)
    assert stats[0] == sum(stats[1:6])
    total = [a+b for a,b in zip(total,stats)]
    print("W",W,stats,flush=True)
print("TOTAL",total,"largest strip denominator",largest_L,flush=True)
```
