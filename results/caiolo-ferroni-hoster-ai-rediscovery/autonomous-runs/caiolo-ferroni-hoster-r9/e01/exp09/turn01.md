```python
from itertools import product
from math import comb, factorial, gcd, prod
from functools import reduce
from fractions import Fraction
from collections import Counter
import sympy as sp

I = range(4)
p = [0 if s == 0 else 4 if s.bit_count() == 1 else
     6 if s.bit_count() == 2 and s != 12 else 8 for s in range(16)]
assert all(p[s] + p[t] >= p[s | t] + p[s & t]
           for s in range(16) for t in range(16))

# Counts >=4 can be clipped to 4: including that block in S costs at most 4.
def rank(v):
    return min(p[s] + sum(v[i] for i in I if not (s >> i & 1))
               for s in range(16))

types = []
for v in product(range(5), repeat=4):
    r = rank(v)
    if all(v[i] == 4 or rank(v[:i] + (v[i]+1,) + v[i+1:]) > r for i in I):
        types.append((r, v))
types.sort()
print("flat types by rank:", sorted(Counter(r for r,v in types).items()))

edges = []
for j, (r,v) in enumerate(types):
    row = []
    for k, (s,u) in enumerate(types[:j]):
        if 0 < s < r and all(a <= b for a,b in zip(u,v)):
            sig = tuple(a if b == 4 and a < 4 else 0 for a,b in zip(u,v))
            w = prod(comb(b,a) for a,b in zip(u,v) if b < 4)
            row.append((k, sig, w))
    edges.append(row)

stable = [S for S in range(64) if not S & (S << 1)]
def gamma(m,n):
    weights = {(a,b,c,d): comb(m,a)*comb(m,b)*comb(n,c)*comb(n,d)
               for a,b,c,d in product(range(4), repeat=4)}
    flags = []
    for (r,v), row in zip(types, edges):
        f = [0] * (1 << max(0,r-1))
        f[0] = 1
        for k,sig,w in row:
            prev = flags[k]
            bit = len(prev)
            count = weights[sig]*w
            for mask,z in enumerate(prev):
                f[bit+mask] += count*z
        flags.append(f)
    h = flags[-1][:]
    for i in range(7):
        for mask in range(128):
            if mask & (1 << i):
                h[mask] -= h[mask ^ (1 << i)]
    assert min(h) >= 0
    return tuple(sum(h[127 ^ S] for S in stable if S.bit_count() == k)
                 for k in range(4))

def disc(g):
    d,c,b,a = g
    return b*b*c*c - 4*a*c**3 - 4*b**3*d - 27*a*a*d*d + 18*a*b*c*d

# Along a flag, each block goes from partial to full at most once.
# Its only size-dependent factor is therefore a binomial of degree <=3.
# Thus each gamma coefficient has degree <=6 separately in m and n.
grid = {(i,j): gamma(4+i,4+j) for i,j in product(range(7),repeat=2)}
print("m=n=4: gamma, discriminant:", grid[0,0], disc(grid[0,0]))

# Exact tensor Newton interpolation in M=m-4, N=n-4.
M,N = sp.symbols("M N")
B = []
for i in range(7):
    f = sp.Poly(prod(M-j for j in range(i)), M)
    B.append([int(f.nth(j))*(720//factorial(i)) for j in range(i+1)])
raw = [Counter() for _ in range(4)]
for i,j in product(range(7),repeat=2):
    weights = [(a,b,(-1)**(i+j-a-b)*comb(i,a)*comb(j,b))
               for a in range(i+1) for b in range(j+1)]
    for k in range(4):
        delta = sum(w*grid[a,b][k] for a,b,w in weights)
        for u,cu in enumerate(B[i]):
            for v,cv in enumerate(B[j]):
                raw[k][u,v] += delta*cu*cv
den = 720**2
q = reduce(gcd, (z for h in raw for z in h.values()), den)
den //= q
P = [sp.Poly.from_dict({ij:z//q for ij,z in h.items() if z}, M,N,domain=sp.ZZ)
     for h in raw]
for m,n in [(4,17),(25,4),(13,19),(31,31)]:
    got = gamma(m,n)
    assert all(f.eval({M:m-4,N:n-4}) == den*z for f,z in zip(P,got))
    print("sample", (m,n), "gamma", got, "disc sign", sp.sign(disc(got)))
print("integer polynomial scale, gamma bidegrees:", den, [f.degree_list() for f in P])

def stats(f):
    c = [int(x) for x in f.coeffs()]
    return (len(c), sum(x<0 for x in c), min(c), int(f.nth(0,0)))

D = disc(P)
print("scaled discriminant: bidegree, total degree, (nonzero terms, negative terms, min coeff, constant):",
      D.degree_list(), D.total_degree(), stats(D))
print("scaled leading and constant gamma coefficient stats:", stats(P[3]), stats(P[0]))

# Look for a smaller certificate: two rational separators for all cubics.
for t in map(Fraction, ["-2","-1","-1/2","-1/3","-1/4","-1/6","-1/8",
                        "-1/12","-1/16","-1/24","-1/32","-1/48","-1/64"]):
    a,b = t.as_integer_ratio()
    f = sum(P[k]*a**k*b**(3-k) for k in range(4))
    if all(x>0 for x in f.coeffs()) or all(x<0 for x in f.coeffs()):
        s = 1 if f.nth(0,0)>0 else -1
        print("uniform separator:", t, "sign", s, "signed stats", stats(s*f))
```
