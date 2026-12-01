```python
from functools import cache
from math import comb, factorial, gcd, isqrt
from fractions import Fraction
from sympy import prevprime, nextprime

# A=(xB-C)/(x-1), B_k=(-x)^k, C_k=(-1)^k. From the definitions,
# H*=A^{-1}B. Compute the bottom row F of A^{-1} on proper flat types.
def gamma(q, n, L, u):
    # n points, L lines, u points per line, one auxiliary top.
    gauss = [[1]]
    for m in range(1, 10):
        row = gauss[-1]
        gauss.append([1] + [row[k-1] + q**k * row[k]
                            for k in range(1, m)] + [1])
    lower = [[1], [1, 1], [1, u, 1], [1, n, L, 1]]
    weights = (1, n, L, 1)
    F = {}
    H = [0]*9
    for a in range(9):
        for b in range(min(3, 8-a)+1):
            r = a+b
            v = [0]*(r+1)
            if r == 0:
                v[0] = 1
            for i in range(a+1):
                for j in range(b+1):
                    k = r-i-j
                    if not k:
                        continue
                    w = (-1)**(k+1) * gauss[a][i] * lower[b][j]
                    for e, c in enumerate(F[i,j]):
                        for h in range(e, e+k+1):
                            v[h] += w*c
            F[a,b] = v
            # Eliminate F(bottom,top): B_k-A_k=(-1)^(k+1)[k]_x.
            k = 9-r
            w = (-1)**(k+1) * gauss[9][a] * weights[b]
            for e, c in enumerate(v):
                for h in range(e, e+k):
                    H[h] += w*c
    assert H == H[::-1]
    g = []
    for i in range(5):
        g.append(H[i] - sum(g[j]*comb(8-2*j,i-j) for j in range(i)))
    return g

# A flag can specify neither a point nor a line, only a point, only a
# line, or an incident point-line pair. Rank 3 contributes multiplicity
# one, but is retained as a proper-flat coordinate when a+3 <= 8.
def basis_values(q):
    z, p, l, pl = [gamma(q,*v) for v in
                   [(0,0,0), (1,0,0), (0,1,0), (0,1,1)]]
    return [[z[i], p[i]-z[i], l[i]-z[i], pl[i]-l[i]] for i in range(5)]

# Old subspace flag counts are polynomials of degree at most binom(9,2).
# Recover them exactly in ordinary powers using integer forward differences.
def interpolate(vals):
    newton = []
    while vals:
        f = factorial(len(newton))
        assert vals[0] % f == 0
        newton.append(vals[0]//f)
        vals = [b-a for a,b in zip(vals,vals[1:])]
    p = []
    for j in reversed(range(len(newton))):
        v = [0]*(len(p)+1)
        for k,c in enumerate(p):
            v[k] -= j*c
            v[k+1] += c
        v[0] += newton[j]
        p = v
    while p and not p[-1]:
        p.pop()
    return tuple(p)

def ev(p,x):
    v = 0
    for c in reversed(p):
        v = v*x+c
    return v

table = [basis_values(q) for q in range(37)]
P = [[interpolate([v[i][j] for v in table]) for j in range(4)]
     for i in range(5)]
assert [[ev(p,43) for p in row] for row in P] == basis_values(43)
print("Rows gamma_0..4; columns 1,n,L,(s+1)L: (degree in q, leading coefficient)")
for row in P:
    print([(len(p)-1,p[-1]) if p else None for p in row])

@cache
def at_q(q):
    return [[ev(p,q) for p in row] for row in P]

def nearest(n, lam):
    m = isqrt(n//lam)
    if m < 2:
        return 2
    a,b = int(prevprime(m+1)),int(nextprime(m))
    return a if 4*n <= lam*(a+b)**2 else b

def primitive(f):
    while f and not f[-1]:
        f.pop()
    d = gcd(*f)
    return [c//d for c in f] if f else []

def sturm(g):
    a = primitive(list(g))
    b = primitive([i*g[i] for i in range(1,len(g))])
    seq = [a]
    while b:
        seq.append(b)
        while a and len(a) >= len(b):
            k = len(a)-len(b)
            c = a[-1] * (1 if b[-1]>0 else -1)
            a = primitive([abs(b[-1])*x - (c*b[i-k] if i>=k else 0)
                           for i,x in enumerate(a)])
        a,b = b,[-c for c in a]
    def var(nums):
        signs = [x>0 for x in nums if x]
        return sum(a!=b for a,b in zip(signs,signs[1:]))
    return (len(seq[-1])-1, var([f[-1]*(-1)**(len(f)-1) for f in seq]),
            var([f[0] for f in seq]))

seen = set()
outcomes = {}
mins = [None]*3
for s in (2,3,4,5,7,8,11,16,31,64):
    for d in (3,4,5,6,8,10,14,18):
        n = (s**d-1)//(s-1)
        L = n*(n-1)//(s*(s+1))
        for lam in (1,14,s+1,32*(s+1),512*(s+1)):
            q = nearest(n,lam)
            key = (s,d,q)
            if key in seen:
                continue
            seen.add(key)
            g = [sum(a*b for a,b in zip(row,(1,n,L,(s+1)*L)))
                 for row in at_q(q)]
            outcome = sturm(g)
            outcomes[outcome] = outcomes.get(outcome,0)+1
            gd,vi,vz = outcome
            if vi-vz < 4-gd:
                print("COUNTEREXAMPLE (s,d,q), gamma, Sturm:", key,g,outcome)
                raise SystemExit
            if key == (2,3,2):
                print("Explicit small case:",key,g,outcome)
                assert g == gamma(q,n,L,s+1)
            for i in (1,2,3):
                R = Fraction(g[i]**2,4*g[i-1]*g[i+1])
                if mins[i-1] is None or R < mins[i-1][0]:
                    mins[i-1] = R,key
print("Distinct cases by (gcd degree, V(-inf), V(0)):",outcomes)
for i,(R,key) in enumerate(mins,1):
    m = (10**6*R.numerator)//R.denominator
    print("minimum gamma_i^2/(4 gamma_{i-1} gamma_{i+1}), i =",i,
          "at",key,"in [m,m+1)/10^6 with m =",m)
```
