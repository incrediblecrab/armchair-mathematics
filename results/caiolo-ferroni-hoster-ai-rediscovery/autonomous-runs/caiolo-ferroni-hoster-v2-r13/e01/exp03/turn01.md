```python
from math import comb, prod
from itertools import product
import sympy as sp

ranks = [tuple(i + 1 for i in range(6) if mask >> i & 1) for mask in range(64)]
W = [[0] * 64 for _ in range(4)]
for S in range(32):
    if S & (S << 1):
        continue
    T = 63 ^ S
    for U in range(64):
        if U & ~T == 0:
            W[S.bit_count()][U] += (-1)**(T.bit_count() - U.bit_count())

def flags(n, R):
    return prod(comb(b, a) for a, b in zip(R, R[1:] + (n,)))

def gammas(q):
    f = [flags(q*q, R) for R in ranks]
    df = [flags(q, R[:-1]) - comb(q, 6)*flags(6, R[:-1])
          if R and R[-1] == 6 else 0 for R in ranks]
    def transform(v):
        return tuple(sum(a*b for a, b in zip(row, v)) for row in W)
    A, L = transform(f), transform(df)
    assert A[0] == comb(q*q - 1, 6) and L[0] == -comb(q - 1, 6)
    return A, L

# Ordinary power coefficients of disc_z(sum_i (A_i + y B_i) z^i).
def mixed_disc(A, B):
    terms = [(1, (1,1,2,2)), (-4, (0,2,2,2)), (-4, (1,1,1,3)),
             (-27, (0,0,3,3)), (18, (0,1,2,3))]
    out = [0]*5
    for k, indices in terms:
        for choices in product(range(2), repeat=4):
            out[sum(choices)] += k*prod((A,B)[b][i] for i,b in zip(indices,choices))
    return out

def differences(v):
    out = []
    while v:
        out.append(v[0])
        v = [b-a for a,b in zip(v,v[1:])]
    return out

# B is the endpoint at m=q^6. With m=q^6*y/(1+y), the discriminant
# multiplied by (1+y)^4 is the quartic with coefficients mixed_disc(A,B).
# Each coefficient is polynomial in q of degree <=48. Forward differences
# at q=7 give its exact coefficients in the binomial(q-7,k) basis.
rows = []
for q in range(7, 57):
    A, L = gammas(q)
    B = tuple(a + q**6*l for a,l in zip(A,L))
    rows.append((*mixed_disc(A,B), *A, *B))
    if q == 7:
        print("q=7: gamma intercept, slope, endpoint:", A, L, B)
        print("q=7: disc in m, ascending coefficients:", mixed_disc(A,L))

certified = True
for name, col in zip([f"D{j}" for j in range(5)] +
                     [f"A{i}" for i in range(4)] + [f"B{i}" for i in range(4)],
                     zip(*rows)):
    ds = differences(list(col))
    assert ds[49] == 0
    deg = max(i for i,c in enumerate(ds) if c)
    bad = [i for i,c in enumerate(ds) if c < 0]
    print(name, "degree", deg, "value at 7", ds[0],
          "min difference through degree", min(ds[:deg+1]), "negative indices", bad)
    certified &= ds[0] > 0 and not bad

print("strict positivity certificate for every integer q>=7 and real 0<=m<=q^6:", certified)
if not certified:
    m = sp.Symbol("m")
    for q in sp.primerange(7, 1000):
        A, L = gammas(q)
        D = sp.Poly.from_list(mixed_disc(A,L)[::-1], m)
        N = q**6
        roots = D.intervals(eps=sp.Rational(1,4), inf=0, sup=N)
        tests = {1, N}
        for (lo,hi), mult in roots:
            tests.update(range(int(sp.floor(lo))-1, int(sp.ceiling(hi))+2))
        neg = next((k for k in sorted(tests) if 1 <= k <= N and D.eval(k) < 0), None)
        if roots or q in (7,11,997):
            print("q", q, "isolating intervals in [0,q^6]", roots, "negative integer", neg)
        if neg is not None:
            print("witness gamma", tuple(a+neg*l for a,l in zip(A,L)), "disc", D.eval(neg))
            break
    else:
        print("no negative discriminant at any admissible integer for primes 7<=q<1000")
```
