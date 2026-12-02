```python
from functools import cache
from math import comb, factorial, gcd
from time import monotonic
import sympy as sp

start = monotonic()
targets = sorted(
    {(p, q) for p in range(3, 20) for q in range(p, 39 - p)}
    | {(p, q) for p in range(3, 9) for q in range(p, 53)},
    key=lambda z: (sum(z), z[0]),
)
nmax = max(map(sum, targets))
# Pack H's coefficients as base-B digits. By Theorem 4.9, H(1) is
# bounded by 2^(n-2) times the number of maximal chains of Pi_n,
# hence by (n!)^2. The recurrence itself uses signed, untruncated integers.
W = (factorial(nmax)**2).bit_length() + 1
B = 1 << W
fac = [factorial(i) for i in range(nmax + 1)]
C = [[comb(i, j) for j in range(i + 1)] for i in range(nmax + 1)]
S = [[0] * (nmax + 1) for _ in range(nmax + 1)]
S[0][0] = 1
for n in range(1, nmax + 1):
    for k in range(1, n + 1):
        S[n][k] = S[n-1][k-1] + k*S[n-1][k]

@cache
def onto(m, h, l):
    # Assign m vertices to h+l distinguished boxes, hitting the last l.
    if l == 0:
        return h**m
    if m < l:
        return 0
    return (h+l)*onto(m-1, h, l) + l*onto(m-1, h, l-1)

@cache
def blocks(a, b, c):
    # After the singleton choices, partition c clique vertices into h
    # blocks. Each of l additional blocks must get both colors.
    out = [0] * (c + min(a, b) + 1)
    for h in range(c + 1):
        if S[c][h]:
            for l in range(min(a, b) + 1):
                out[h+l] += (S[c][h] * (onto(a,h,l)//fac[l])
                             * onto(b,h,l))
    return tuple((k, m) for k, m in enumerate(out) if m)

@cache
def canon(a, b, c):
    # A color class of size one is a universal vertex.
    if a == 1:
        a, c = 0, c+1
    if b == 1:
        b, c = 0, c+1
    return min(a,b), max(a,b), c

@cache
def H(a, b, c):
    n = a+b+c
    if n == 1:
        return 1
    r = n-1
    bydrop = [0] * n
    for i in range(a+1):
        for j in range(b+1):
            choices = C[a][i]*C[b][j]
            A, D = a-i, b-j
            for k, m in blocks(min(A,D), max(A,D), c):
                d = n-i-j-k
                if d:
                    bydrop[d] += choices*m*H(*canon(i,j,k))
    assert bydrop[r] == 1
    # Props. 4.6-4.7: (F*)^{-1} H* = (zeta^rev)^sgn.
    num = (-1 if r % 2 else 1) * ((B-1) << (W*r))
    for d in range(1, r+1):
        v = bydrop[d]
        term = (v << (W*(d+1))) - v
        num += term if d % 2 else -term
    value, rem = divmod(num, B-1)
    assert rem == 0 and value > 0
    return value

def gamma(p, q):
    D = p+q-2
    v = H(*canon(p,q,0))
    h = [(v >> (W*j)) & (B-1) for j in range(D+1)]
    assert v >> (W*(D+1)) == 0 and h == h[::-1]
    # Independent check: signed linear coefficient of chromatic polynomial.
    assert h[0] == sum((-1)**(p+i)*S[p][i]*fac[i-1]*i**q
                       for i in range(1,p+1))
    g = []
    for j in range(D//2+1):
        g.append(h[j] - sum(z*C[D-2*i][j-i] for i,z in enumerate(g)))
    assert all(z >= 0 for z in g) and g[0] > 0
    while g[-1] == 0:
        g.pop()
    return g

def primitive(f):
    m = gcd(*f)
    return [v//m for v in f] if m > 1 else f

def sturm(g):
    # Descending coefficients. Every normalization is by a POSITIVE scalar.
    a = primitive(list(reversed(g)))
    b = primitive([z*(len(a)-1-i) for i,z in enumerate(a[:-1])])
    seq = [a]
    while b:
        seq.append(b)
        if len(b) == 1:
            break
        r = a
        while len(r) >= len(b):
            common = gcd(r[0], b[0])
            u = abs(b[0])//common
            v = (r[0]//common) * (1 if b[0] > 0 else -1)
            r = ([u*r[i]-v*b[i] for i in range(1,len(b))]
                 + [u*z for z in r[len(b):]])
            while r and not r[0]:
                r.pop(0)
        a, b = b, primitive([-z for z in r])
    if len(seq[-1]) > 1:
        t = sp.Symbol("t")
        sq = sp.Poly.from_list(list(reversed(g)), t, domain=sp.ZZ).sqf_part()
        return sturm([int(z) for z in reversed(sq.all_coeffs())])
    def variations(values):
        signs = [z > 0 for z in values if z]
        return sum(x != y for x,y in zip(signs, signs[1:]))
    return (len(g)-1,
            variations(f[0]*(-1)**(len(f)-1) for f in seq),
            variations(f[-1] for f in seq))

assert gamma(3,3) == [31,357,175]
checked = {}
profiles = {}
for p,q in targets:
    g = gamma(p,q)
    m, left, right = sturm(g)
    checked.setdefault(p, []).append(q)
    key = (len(g)-1-m, m-(left-right), right)
    profiles[key] = profiles.get(key,0) + 1
    if (p,q) in {(3,3),(3,6),(4,4),(5,5),(8,8)}:
        print("sample", (p,q), "gamma ascending", g,
              "sqfree degree,V(-inf),V(0)", (m,left,right), flush=True)
    if left-right < m:
        print("FIRST FAILURE", (p,q), "gamma ascending", g,
              "sqfree degree,V(-inf),V(0)", (m,left,right), flush=True)
        break
    if monotonic()-start > 245:
        print("time cutoff", flush=True)
        break

print("tested count", sum(map(len,checked.values())))
print("inclusive q ranges by p",
      [(p,min(qs),max(qs)) for p,qs in sorted(checked.items())])
print("profile counts (degree loss to sqfree, negative-root deficit, V(0))",
      profiles)
print("elapsed seconds", round(monotonic()-start,2))
```
