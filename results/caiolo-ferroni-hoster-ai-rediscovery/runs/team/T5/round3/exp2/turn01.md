```python
from itertools import product, combinations_with_replacement
from math import comb, prod
from fractions import Fraction
from collections import Counter, defaultdict

zero = (0,)*4
top = (3,)*4  # 3 denotes a whole class; only three copies can ever be matched.

def rank(c):
    a,b,d,e = sorted(c)
    return min(a+b+d+e, 6, 3+a+b+d, 5+a+b)

R = {c: rank(c) for c in product(range(4), repeat=4)
     if all(rank(c[:i]+(v+1,)+c[i+1:]) > rank(c)
            for i,v in enumerate(c) if v < 3)}
types = sorted(R, key=R.get)
lower = {c: [b for b in types if R[b] < R[c] and all(x<=y for x,y in zip(b,c))]
         for c in types}
print("Flat types by rank:", sorted(Counter(R.values()).items()))

def compute(n, check_flags=False):
    actual = {c: tuple(s if v==3 else v for s,v in zip(n,c)) for c in types}
    A = {zero: [1]}
    chains = {zero: {0:1}}
    for c in types[1:]:
        r = R[c]
        # At proper flats compute F* via Prop. 4.6. At the top combine
        # Props. 4.6 and 4.7: the last geometric sum stops one power earlier.
        h = [0]*(r+1-(c==top))
        flags = defaultdict(int)
        for b in lower[c]:
            m = prod(comb(y,x) for x,y in zip(actual[b],actual[c]))
            u = r-R[b]
            w = m if u%2 else -m
            for j,a in enumerate(A[b]):
                for k in range(u+1-(c==top)):
                    h[j+k] += w*a
            if check_flags:
                bit = 0 if c==top else 1<<(r-1)
                for mask,v in chains[b].items():
                    flags[mask|bit] += m*v
        A[c] = h
        if check_flags:
            chains[c] = flags
    h = A[top]
    g0 = h[0]
    g1 = h[1]-5*g0
    g2 = h[2]-10*g0-3*g1
    assert h == h[::-1]
    if check_flags:
        beta = [chains[top][i] for i in range(32)]
        for j in range(5):
            for i in range(32):
                if i & (1<<j):
                    beta[i] -= beta[i^(1<<j)]
        g = [0,0,0]
        for s in range(16):
            if not (s & (s<<1)):
                g[s.bit_count()] += beta[31^s]
        assert tuple(g) == (g0,g1,g2)
    return g0,g1,g2

grid = {n: compute(n,True) for n in combinations_with_replacement((4,5,6),4)}
powers = list(product(range(3),repeat=4))
# Twice the coefficients of the Lagrange cardinal polynomials on y=0,1,2.
L = ((2,-3,1),(0,4,-2),(0,-1,1))
values = {a: grid[tuple(sorted(4+i for i in a))] for a in powers}
C = {}
for p in powers:
    v = [0,0,0]
    for a,g in values.items():
        w = prod(L[i][j] for i,j in zip(a,p))
        for k in range(3):
            v[k] += w*g[k]
    C[p] = tuple(Fraction(z,16) for z in v)

print("Shifted ordinary monomial coefficients, one per permutation orbit: exponent : g0,g1,g2")
for p,v in C.items():
    assert v == C[tuple(sorted(p))]
    if p == tuple(sorted(p,reverse=True)) and any(v):
        print(''.join(map(str,p)), *(str(z) for z in v))

def ev(n):
    return tuple(sum(g[k]*prod((s-4)**i for s,i in zip(n,p)) for p,g in C.items())
                 for k in range(3))

for n in ((4,4,4,4),(6,6,6,6),(4,7,13,31)):
    a,b,c = compute(n,True)
    assert ev(n) == (a,b,c)
    print("n, gamma, D, H* ascending:",n,(a,b,c),b*b-4*a*c,
          (a,5*a+b,10*a+3*b+c,10*a+3*b+c,5*a+b,a))

D = defaultdict(Fraction)
for p,(a,b,c) in C.items():
    for q,(e,f,g) in C.items():
        D[tuple(i+j for i,j in zip(p,q))] += b*f-4*a*g
nz = {p:v for p,v in D.items() if v}
print("Shifted D: constant, total degree, #nonzero, #negative, smallest nonzero:",
      D[zero],max(map(sum,nz)),len(nz),sum(v<0 for v in nz.values()),min(nz.values()))
for k in (2,3,4,5,6,8,10):
    # Coefficients of -k^2 G(-1/k).
    s = {p:k*b-k*k*a-c for p,(a,b,c) in C.items()}
    if all(v>=0 for v in s.values()) and s[zero]>0:
        print("Common gamma separator -1/%d: constant, #positive, smallest positive:"%k,
              s[zero],sum(v>0 for v in s.values()),min(v for v in s.values() if v>0))
```
