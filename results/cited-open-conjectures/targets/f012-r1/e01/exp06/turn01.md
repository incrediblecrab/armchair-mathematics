```python
from functools import cache
from collections import Counter
from math import comb, factorial, prod
from fractions import Fraction
from itertools import product
from sympy import primerange

def mul(a, b):
    v = [0] * (len(a) + len(b) - 1)
    for i, x in enumerate(a):
        if x:
            for j, y in enumerate(b):
                v[i+j] += x*y
    return tuple(v)

def parts(n, lo=1):
    if n == 0:
        yield ()
    for i in range(lo, n+1):
        for rest in parts(n-i, i):
            yield (i,) + rest

@cache
def types(n):
    rows = []
    for L in parts(n):
        z = prod(l**a * factorial(a) for l, a in Counter(L).items())
        D = (1,)
        for l in L:
            D = mul(D, (1,) + (0,)*(l-1) + (-1,))
        rows.append((L, factorial(n)//z, D))
    assert sum(w for _, w, _ in rows) == factorial(n)
    return rows

def cube_counts(L, k, p, generic=False):
    # p=1 denotes the ordinary lattice. Generic evaluations always use
    # the p>n odd-prime formula, even at composite interpolation nodes.
    c, e = len(L), sum(l % 2 == 0 for l in L)
    j = 0 if generic else sum(l % p == 0 for l in L)
    q = p*k + 1
    u, rem = divmod(q**c + (p-1)*q**j, p)
    assert rem == 0
    if not generic and p == 2:
        allowed = (sum(L)*k) % 2 == 0
    else:
        allowed = k % 2 == 0 or e == c
    return u, q**e if allowed else 0

# Check both fixed-count formulas by enumerating actual lattice points.
for n in range(1, 5):
    for L, _, _ in types(n):
        perm, start = [], 0
        for l in L:
            perm.extend(start + (i+1) % l for i in range(l))
            start += l
        for k, p in product(range(3), (1, 2, 3, 5)):
            pts = (v for v in product(range(p*k+1), repeat=n) if sum(v) % p == 0)
            a = b = 0
            for v in pts:
                w = tuple(v[i] for i in perm)
                a += v == w
                b += all(x+y == p*k for x, y in zip(v, w))
            assert (a, b) == cube_counts(L, k, p)

@cache
def cubes(n, k, p, generic):
    u, s = [0]*(n+1), [0]*(n+1)
    for L, w, D in types(n):
        a, b = cube_counts(L, k, p, generic)
        for i, x in enumerate(D):
            u[i] += w*a*x
            s[i] += w*b*x if i % 2 == 0 else -w*b*x
    return tuple(u), tuple(s)

@cache
def A(r, k):
    if r == 0:
        return (1,)
    # For either polygon, the one-cycle rotation average is
    # 1+x^2 + binom(k+1,2)*(1-x)^2.
    b = k*(k+1)//2
    v = [0]*(2*r+1)
    for l in range(1, r+1):
        for i, x in enumerate(A(r-l, k)):
            v[i] += (1+b)*x
            v[i+l] -= 2*b*x
            v[i+2*l] += (1+b)*x
    assert all(x % r == 0 for x in v)
    return tuple(x//r for x in v)

@cache
def blocks(r, k):
    a = A(r, k)
    doubled = [0]*(2*len(a)-1)
    doubled[::2] = a
    return mul((1,-1), mul(a,a)), mul((1,-1), doubled)

def raw(r, n, p, generic=False):
    d = 4*r+n
    out = [0]*(d+3)
    for k in range(len(out)):
        U, S = cubes(n, k, p, generic)
        B, T = blocks(r, k)
        for i in range(min(n+1, len(out)-k)):
            for j in range(min(len(B), len(out)-k-i)):
                out[k+i+j] += U[i]*B[j] + S[i]*T[j]
    assert out[d+1:] == [0,0]
    return out[:d+1]  # scaled by 2*n!

def identity(r, n, p, polygon_order):
    d = 4*r+n
    vals = [(1+polygon_order*(k*(k+1)//2))**(2*r)
            * cube_counts((1,)*n, k, p)[0] for k in range(d+3)]
    h = [sum((-1)**i * comb(d+1,i) * vals[m-i]
             for i in range(min(m,d+1)+1)) for m in range(d+3)]
    assert h[d+1:] == [0,0]
    assert sum(h) == factorial(d)*polygon_order**(2*r)*p**(n-1)//(2**(2*r))
    return h[:d+1]

def numeric(r, n, p, order):
    v = raw(r,n,p)
    den = 2*factorial(n)
    assert all(x % den == 0 for x in v)
    a, h = [x//den for x in v], identity(r,n,p,order)
    assert all(0 <= x <= y for x,y in zip(a,h))
    return a, h

hits = []
for r in range(1,11):
    for n in range(1,15):
        if (r,n) == (1,1):
            continue
        a,h = numeric(r,n,1,6)
        hits.extend(("hex",r,n,m,y) for m,(x,y) in enumerate(zip(a,h)) if y and not x)
        if (r,n) in ((2,1),(1,3),(3,1)):
            print("ordinary hex", (r,n), "trivial =", a, "identity =", h)
print("ordinary hex: 139 cases; hits =", hits)

def forward(v):
    row = list(v)
    ans = []
    while row:
        ans.append(row[0])
        row = [y-x for x,y in zip(row,row[1:])]
    return ans

for n in range(1,13):
    d, den = 4+n, 2*factorial(n)
    finite = [1] + list(primerange(2,n+1))
    if 2 not in finite:
        finite.append(2)
    for p in finite:
        a, h = numeric(1,n,p,3)
        hits.extend(("tri",n,p,m,y) for m,(x,y) in enumerate(zip(a,h)) if y and not x)
        if n in (3,5):
            print("triangle", (n,p), "trivial =", a)
    # Degree <= n-1: the identity-coset count has degree c-1,
    # and the exchange-coset count has degree e <= floor(n/2).
    base = n+1
    nodes = [raw(1,n,p,True) for p in range(base,base+n+1)]
    diffs = [forward(col) for col in zip(*nodes)]
    assert all(row[-1] == 0 for row in diffs)
    diffs = [row[:-1] for row in diffs]
    zero, uncert = [], []
    for m, row in enumerate(diffs):
        if not any(row):
            zero.append(m)
        elif row[0] <= 0 or min(row) < 0:
            uncert.append((m,row))
    print("generic odd primes; n =", n, "identically zero degrees =",zero,
          "not certified strictly positive by forward differences =",uncert)
    if n in (3,5):
        print("  Newton rows in binom(p-%d,i), scaled by %d:" % (base,den), diffs)
        q = next(iter(primerange(n+1,2*n+3)))
        a,h = numeric(1,n,q,3)
        print("  first large prime",q,"trivial =",a,"identity =",h)
print("all finite-parameter counterexample candidates:", hits)
```
