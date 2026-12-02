```python
from collections import Counter, defaultdict
from functools import cache
from math import comb, gcd, lcm

def add_product(out, p, q):
    for (a, b), v in p.items():
        for (c, e), w in q.items():
            out[a+c, b+e] += v*w

# [u^k] of X, Y, Z. The z exponent is implicit by homogeneity.
@cache
def tree(t, k):
    if k == 0:
        return {((1, 0), (0, 1), (0, 0))[t]: 1}
    out = defaultdict(int)
    for h in range(k):
        add_product(out, tree((t+1)%3, h), tree((t+2)%3, k-1-h))
    return dict(out)

# Each chosen base vertex must receive a nonempty extension.
@cache
def forest(types, k):
    if not types:
        return {(0, 0): 1} if k == 0 else {}
    out = defaultdict(int)
    for h in range(1, k-len(types)+2):
        add_product(out, tree(types[0], h), forest(types[1:], k-h))
    return dict(out)

@cache
def kernel(r):
    terms = []
    for h in range(r+1):
        for k in range(r-h+1):
            for m in range(r-h-k+1):
                f = forest((0,)*h + (1,)*k + (2,)*m, r)
                if f:
                    shifts = [(a-h, b-k, v) for (a, b), v in f.items()]
                    assert all(dx+dy >= 0 for dx, dy, _ in shifts)
                    terms.append((h, k, m, shifts))
    return terms

choose = cache(comb)

def append(F, n, r):
    out = defaultdict(int)
    for (a, b), v in F.items():
        z = n+1-a-b
        for h, k, m, shifts in kernel(r):
            if h > a or k > b or m > z:
                continue
            w = v*choose(a,h)*choose(b,k)*choose(z,m)
            for dx, dy, mult in shifts:
                if a+b+dx+dy <= 21:
                    out[a+dx, b+dy] += w*mult
    if n+r+1 <= 21:
        vertices = n+1
        assert sum(out.values())*(vertices+2*r) == (
            sum(F.values())*vertices*comb(vertices+2*r, r))
    n += r
    assert all(a%2 == (n+1)%2 and b%2 == n%2 and a+b <= n+1
               for a, b in out)
    return dict(out), n

def primitive(p):
    while p and not p[-1]:
        p.pop()
    if not p:
        return []
    g = gcd(*p)
    return [v//g for v in p]

# A positive multiple of the Euclidean remainder, using only integers.
def remainder(a, b):
    b = b if b[-1] > 0 else [-v for v in b]
    a = a[:]
    while len(a) >= len(b):
        shift = len(a)-len(b)
        g = gcd(a[-1], b[-1])
        u, v = b[-1]//g, a[-1]//g
        a = [u*w for w in a]
        for j, w in enumerate(b):
            a[j+shift] -= v*w
        a = primitive(a)
    return a

def variations(values):
    signs = [v > 0 for v in values if v]
    return sum(a != b for a, b in zip(signs, signs[1:]))

def sturm(p):
    a = primitive(p[:])
    b = primitive([j*a[j] for j in range(1, len(a))])
    chain = [a, b]
    while len(b) > 1:
        rem = remainder(a, b)
        if not rem:
            break
        a, b = b, [-v for v in rem]
        chain.append(b)
    sf_degree = len(p)-len(chain[-1])
    vm = variations(f[-1]*(-1)**(len(f)-1) for f in chain)
    v0 = variations(f[0] for f in chain)
    vp = variations(f[-1] for f in chain)
    return sf_degree, vm, v0, vp

hits = []
for L in (4, 8, 16, 32):
    F, n = {(1, 0): 1}, 0
    for r in [2]*L + [5]*L:
        F, n = append(F, n, r)
    signatures = Counter()
    best = None
    for b in range(1, L+1):
        F, n = append(F, n, 3)
        for i in range(3):
            d = n//2-i
            c = [F.get((2*i+(n+1)%2, 2*j+n%2), 0) for j in range(9)]
            assert min(c) > 0 and (i != 0 or c[0] == 1)
            den = [comb(d,j) for j in range(9)]
            D = lcm(*den)
            J = primitive([c[j]*comb(8,j)*(D//den[j]) for j in range(9)])
            sig = sturm(J)
            signatures[sig] += 1
            sf, vm, v0, vp = sig
            if vm-vp < sf:
                hits.append((n, L, b, i, d, c, J, sig))
            if (L,b,i) == (4,1,2):
                print("checkpoint L,b,i,N,d:", L,b,i,n,d,
                      "\nc[0:9]:", c, "\nprimitive J, ascending:", J,
                      "\n(squarefree degree,V(-inf),V(0),V(+inf)):", sig, flush=True)
            for j in range(1,8):
                num = c[j]**2*j*(d-j)
                div = c[j-1]*c[j+1]*(j+1)*(d-j+1)
                if best is None or num*best[1] < best[0]*div:
                    best = (num, div, b, i, j)
    num, div, b, i, j = best
    print("L", L, "Sturm signatures:", dict(signatures),
          "min normalized Newton ratio floored at scale 10000:", 10000*num//div,
          "at (b,i,j):", (b,i,j), flush=True)
print("deficits:", len(hits), "smallest by (N,L,b,i):", min(hits) if hits else None)
```
