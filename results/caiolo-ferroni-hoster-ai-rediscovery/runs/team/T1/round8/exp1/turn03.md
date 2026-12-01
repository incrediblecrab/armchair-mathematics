```python
from itertools import product
from math import comb, factorial
from fractions import Fraction
import sympy as sp

# Seek rank-only rational separators for H1, using Eulerian gamma roots
# as reference points so the same prescription can be used as m changes.
X = 1 << 192
assert factorial(34) * 2**30 < X  # bounds H*(1) by Theorem 4.9 and maximal-chain labeling
powers = [X**j for j in range(35)]
steps = [(X*p - 1)//(X-1) for p in powers]
cap = (24,5,5)
C = [[comb(i,j) for j in range(i+1)] for i in range(25)]

def nr(k,i,j):
    return 1+(i>0)+(j>0) if k else min(3,min(2,i)+min(2,j))

def gamma(H):
    n = len(H)-1
    h = H[:]
    g = []
    for j in range(n//2+1):
        g.append(h[j])
        for i in range(n-2*j+1):
            h[i+j] -= g[-1]*comb(n-2*j,i)
    assert not any(h)
    return g

J, ranks, rows = {}, {}, {}
for v in product(*(range(n+1) for n in cap)):
    k,i,j = v
    rn = nr(*v)
    if any(nr(*(v[h]-(s==h) for h in range(3))) < rn for s in range(3) if v[s]):
        continue
    r = sum(v)-rn
    ranks[v] = r
    agg = [0]*(r+1)
    for u in product(*(range(n+1) for n in v)):
        if u in J:
            agg[r-ranks[u]] += C[k][u[0]]*C[i][u[1]]*C[j][u[2]]*J[u]
    # J[v]=(-1)^r H*_{(N|v)*}(X); the signed convolution is triangular.
    J[v] = powers[r] - sum(s*z for s,z in zip(steps,agg))
    if k < 4 or (i,j) not in ((3,3),(3,5),(5,5)):
        continue
    h = (-1)**r*J[v]
    H = []
    for _ in range(r):
        h,c = divmod(h,X)
        H.append(c)
    assert h == 0 and H == H[::-1]
    g = gamma(H)
    assert g[0] == (i-1)*(j-1)*(2*k+i+j-2)//2
    rows[v] = g
assert len(rows) == 63
print("independent packed H* example (m,a,b)=(4,3,3):", rows[4,3,3], "in gamma basis")

t = sp.symbols("t")
roots = {}
A = [1]
for r in range(1,32):
    A = [(r-k)*(A[k-1] if k else 0)+(k+1)*(A[k] if k<len(A) else 0)
         for k in range(r)]
    if r < 7:
        continue
    P = sp.Poly.from_list(gamma(A)[::-1],t,domain="ZZ")
    isol = P.intervals(eps=sp.Rational(1,2**75),fast=True)
    assert len(isol) == P.degree() and all(e==1 and hi<0 for (lo,hi),e in isol)
    roots[r] = [(Fraction(-hi),Fraction(-lo)) for (lo,hi),e in reversed(isol)]

def sign_at(g,q):
    p,d = q.numerator,q.denominator
    acc,power = g[-1],1
    for c in reversed(g[:-1]):
        power *= d
        acc = c*power-p*acc
    return (acc>0)-(acc<0)

orient = {}
for v,g in rows.items():
    pairs = roots[ranks[v]]
    vals = [(sign_at(g,lo),sign_at(g,hi)) for lo,hi in pairs]
    orient[v] = next((s for s in (1,-1) if
                      all(a==b==s*(-1)**i for i,(a,b) in enumerate(vals))),0)
print("Eulerian root magnitudes first / H1 first / not interlacing:",
      [list(orient.values()).count(s) for s in (1,-1,0)])
print("exceptions to Eulerian first:", [v for v,s in orient.items() if s!=1])

def rounded(q,L,up):
    e = q.numerator.bit_length()-q.denominator.bit_length()
    if Fraction(2)**e > q:
        e -= 1
    step = Fraction(2)**e / L
    z = q/step
    return step*((-(-z.numerator//z.denominator)) if up else z.numerator//z.denominator)

for L in (1,2,4,8,16,32,64,128):
    success = {}
    for up in (False,True):
        ok = []
        for v,g in rows.items():
            cutpairs = [(rounded(lo,L,up),rounded(hi,L,up)) for lo,hi in roots[ranks[v]][1:]]
            if all(a==b and sign_at(g,a)==(-1)**j for j,(a,b) in enumerate(cutpairs,1)):
                ok.append(v)
        success[up] = ok
    print("grid steps/octave", L, "round down/up pass:",len(success[False]),len(success[True]))
    if max(map(len,success.values())) == len(rows):
        up = len(success[False]) != len(rows)
        print("all 63 separated, rounding", "up" if up else "down")
        for r in (7,11,27,31):
            print("r",r,"q for cuts -q:",
                  [str(rounded(lo,L,up)) for lo,hi in roots[r][1:]])
        break
```
