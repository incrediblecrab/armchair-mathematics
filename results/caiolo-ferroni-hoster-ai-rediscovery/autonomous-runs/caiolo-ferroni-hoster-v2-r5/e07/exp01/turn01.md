```python
from functools import cache
from math import comb, gcd
from collections import Counter
from time import monotonic

@cache
def gauss(n, k, q):
    if k < 0 or k > n:
        return 0
    if k == 0 or k == n:
        return 1
    return gauss(n-1, k-1, q) + q**k * gauss(n-1, k, q)

@cache
def spanning(j, k, s):
    # k-point subsets spanning a fixed j-dimensional vector space.
    N = (s**j - 1)//(s - 1)
    if k < j or k > N:
        return 0
    return comb(N, k) - sum(gauss(j, h, s)*spanning(h, k, s)
                             for h in range(j))

@cache
def admissible(j, k, deficit, s):
    return sum(gauss(j, h, s)*spanning(h, k, s)
               for h in range(max(0, k-deficit+1), min(k, j)+1))

def rows(n):
    return [[0]*(i//2+1) for i in range(n)]

def accumulate(row, p, count):
    for i, c in enumerate(p):
        row[i] += count*c

@cache
def L(d):
    # (1+x+...+x^d)/(1+x)^d in t=x/(1+x)^2.
    return tuple((-1)**i * comb(d-i, i) for i in range(d//2+1))

def finish(row, dual):
    # Prop. 4.6. For H*, Prop. 4.7 cancels x^d from the gap factor.
    n = len(row)
    result = [0]*((n-int(dual))//2+1)
    for h, p in enumerate(row):
        d = n-h
        sign = 1 if d%2 else -1
        for j, c in enumerate(L(d-int(dual))):
            for i, v in enumerate(p):
                result[i+j] += sign*c*v
    return tuple(result)

@cache
def lower_aug(f, k, q):
    # Augmented dual gamma for subspaces of F_q^f times Boolean(k).
    if f+k == 0:
        return (1,)
    row = rows(f+k)
    for p in range(f+1):
        for i in range(k+1):
            if (p, i) != (f, k):
                accumulate(row[p+i], lower_aug(p, i, q),
                           gauss(f, p, q)*comb(k, i))
    return finish(row, False)

def gamma(a, b, q, s):
    upper = []
    for j in range(b+1):
        n = a+j
        row = rows(n)
        for f in range(a):
            cf = gauss(a, f, q)
            for k in range(n-f):
                m = admissible(j, k, a-f, s)
                if m:
                    accumulate(row[f+k], lower_aug(f, k, q), cf*m)
        for h, p in enumerate(upper):
            accumulate(row[a+h], p, gauss(j, h, s))
        upper.append(finish(row, j == b))
    return upper[-1]

def primitive(p):
    p = list(p)
    while p and not p[-1]:
        p.pop()
    if not p:
        return ()
    g = gcd(*p)
    return tuple(c//g for c in p)

def remainder(p, b):
    # Positive scaling at every step preserves the Sturm signs.
    while len(p) >= len(b):
        k = len(p)-len(b)
        u = p[-1] if b[-1] > 0 else -p[-1]
        z = [abs(b[-1])*c for c in p]
        for j, c in enumerate(b):
            z[k+j] -= u*c
        p = primitive(z)
    return p

def sturm(p):
    p = primitive(p)
    seq = [p, primitive([i*p[i] for i in range(1, len(p))])]
    while seq[-1]:
        seq.append(tuple(-c for c in remainder(seq[-2], seq[-1])))
    return seq[:-1]

def squarefree_sturm(g):
    assert g[0] != 0
    p = primitive(g)
    seq = sturm(p)
    h = seq[-1]
    if len(h) > 1:
        z = list(p)
        quot = [0]*(len(p)-len(h)+1)
        for k in reversed(range(len(quot))):
            c, rem = divmod(z[k+len(h)-1], h[-1])
            assert rem == 0
            quot[k] = c
            for j, v in enumerate(h):
                z[k+j] -= c*v
        assert not any(z)
        seq = sturm(quot)
        assert len(seq[-1]) == 1
    def changes(values):
        signs = [v > 0 for v in values if v]
        return sum(x != y for x, y in zip(signs, signs[1:]))
    return (len(seq[0])-1,
            changes([p[-1]*(-1)**(len(p)-1) for p in seq]),
            changes([p[0] for p in seq]))

def expand_gamma(g, d):
    return tuple(sum(v*comb(d-2*i, k-i) for i, v in enumerate(g)
                     if 0 <= k-i <= d-2*i) for k in range(d+1))

def direct_binary(a, b):
    # Independent check: explicit subsets, rank-test for flats, then Defs. 2.4/3.1.
    def binary_ranks(n):
        N = 2**n-1
        out = []
        for mask in range(1 << N):
            basis = {}
            for j in range(N):
                if mask >> j & 1:
                    v = j+1
                    while v and v.bit_length() in basis:
                        v ^= basis[v.bit_length()]
                    if v:
                        basis[v.bit_length()] = v
            out.append(len(basis))
        return out
    A, B = binary_ranks(a), binary_ranks(b)
    na = 2**a-1
    full = len(A)*len(B)-1
    ranks = [min(A[m & (len(A)-1)] + (m >> na).bit_count(), a+B[m >> na])
             for m in range(full+1)]
    flats = sorted((m for m in range(full+1)
                    if all(ranks[m | (1 << i)] > ranks[m]
                           for i in range(full.bit_length()) if not m >> i & 1)),
                   key=lambda m: (ranks[m], m))
    mu, H = {}, {0:(1,)}
    for t in flats:
        below = [w for w in flats if w != t and w & t == w]
        mu[t,t] = 1
        if not t:
            continue
        out = [0]*ranks[t]
        for w in below:
            d = ranks[t]-ranks[w]
            c = [0]*(d+1)
            for v in below:
                if w & v == w:
                    c[ranks[v]-ranks[w]] += mu[w,v]
            mu[w,t] = c[d] = -sum(c)
            partial = 0
            for j in range(d):
                partial += c[j]
                for i, v in enumerate(H[w]):
                    out[i+j] += (-1)**(d+1)*partial*v
        H[t] = tuple(out)
    return len(flats), H[full]

for a, b in [(2, 3), (3, 2)]:
    nf, H = direct_binary(a, b)
    g = gamma(a, b, 2, 2)
    assert H == expand_gamma(g, a+b-1)
    print("kernel checkpoint (a,b,q,s), flats, H*, G, (sqf degree,V-,V0):",
          (a,b,2,2), nf, H, g, squarefree_sturm(g), flush=True)

start = monotonic()
fields = (2,3,4,8,16,64)
grid = {}
counts = Counter()
closest = None
failures = []
for r in range(5,16):
    for a in range(2,r-1):
        b = r-a
        for q in fields:
            for s in fields:
                key = (a,b,q,s)
                g = grid[key] = gamma(*key)
                d, vm, vz = squarefree_sturm(g)
                counts[(r, d, vm-vz)] += 1
                if vm-vz != d:
                    failures.append((key,g,d,vm,vz))
                    print("DEFICIT (not yet independently verified)", failures[-1], flush=True)
                m = len(g)-1
                assert all(c > 0 for c in g) and m == (r-1)//2
                for i in range(1,m):
                    num = g[i]**2*i*(m-i)
                    den = g[i-1]*g[i+1]*(i+1)*(m-i+1)
                    if closest is None or num*closest[1] < den*closest[0]:
                        closest = (num,den,key,i)
    print("rank",r,"(squarefree degree,negative roots,count)",
          [(d,n,k) for (rr,d,n),k in counts.items() if rr==r],
          "seconds",round(monotonic()-start,1),flush=True)
num,den,key,i = closest
print("grid size",len(grid),"deficits",len(failures))
print("smallest normalized Newton ratio: floor(10^6 R), parameters, index",
      10**6*num//den,key,i)
print("G at that point",grid[key])
```
