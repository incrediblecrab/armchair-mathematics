```python
from functools import cache
from math import comb
import sympy as sp
from sympy.polys.rings import ring

R, q, n = ring("q,n", sp.ZZ)
zero, one = R.zero, R.one

@cache
def G(k, j):
    if not 0 <= j <= k:
        return zero
    if j == 0 or j == k:
        return one
    return G(k-1, j-1) + q**j * G(k-1, j)

def gamma(N):
    @cache
    def flags(kind, k, mask):
        if not mask:
            return one
        h = mask.bit_length()
        rest = mask ^ (1 << (h-1))
        assert h < k + (kind == "C")
        if kind == "P":
            terms = [(G(k,h), "P", h)]
        elif kind == "C":
            terms = [(G(k,h), "P", h), (G(k,h-1), "C", h-1)]
        else:
            e = G(k-2,h-2)
            terms = [(G(k,h)-e, "P", h), (e, "T", h),
                     (N*q**(2*(h-1))*G(k-2,h-1), "C", h-1)]
        return sum((c * flags(t,j,rest) for c,t,j in terms if c), zero)

    beta = [flags("T",7,m) for m in range(64)]
    for i in range(6):
        for m in range(64):
            if m & (1 << i):
                beta[m] = beta[m] - beta[m ^ (1 << i)]
    return [sum((beta[63 ^ m] for m in range(32)
                 if m.bit_count() == j and not (m & (m << 1))), zero)
            for j in range(4)]

base, at1 = gamma(0), gamma(1)
slope = [v-u for u,v in zip(base, at1)]
g = [u+n*v for u,v in zip(base, slope)]
assert gamma(n) == g
d,c,b,a = g
D = b*b*c*c - 4*a*c**3 - 4*b**3*d - 27*a*a*d*d + 18*a*b*c*d
assert max(j for i,j in D) <= 4

def dense(p):
    terms = {i:int(v) for (i,j),v in p.items()}
    lo, hi = min(terms), max(terms)
    return lo, [terms.get(i,0) for i in range(lo,hi+1)]

for j in range(4):
    print("gamma", j, "base,slope as (lowest q power, ascending coefficients):",
          dense(base[j]), dense(slope[j]))

def sliced(p, j):
    return {i:int(v) for (i,k),v in p.items() if k == j}

def shift(f, k):
    return [sum(v*comb(i,h)*k**(i-h) for i,v in f.items() if i>=h)
            for h in range(max(f)+1)]

for j in range(5):
    f = sliced(D,j)
    if not f:
        print("D slice", j, "zero")
        continue
    e = min(f)
    reduced = {i-e:v for i,v in f.items()}
    s = shift(reduced,2)
    print("D slice",j,"lowest/highest q power",e,max(f),
          "min raw nonzero coeff",min(reduced.values()),
          "min coeff after stripping q power and shifting q=2+u",min(s),
          "constant after shift",s[0])

z = sp.Symbol("z")
for Q in [2,3,4,5,7,8,9,16,31,64,127,1024,65536]:
    coeff = [sum(v*Q**i for i,v in sliced(D,j).items()) for j in range(5)]
    if Q == 2:
        print("q=2 gamma base/slope",
              [(sum(int(v)*2**i for (i,_),v in p.items()),
                sum(int(v)*2**i for (i,_),v in s.items()))
               for p,s in zip(base,slope)])
        print("q=2 discriminant coeff ascending", coeff)
    if all(v >= 0 for v in coeff) and coeff[0] > 0:
        print("q",Q,": D>0 on n>=0 by coefficients")
    else:
        p = sp.Poly(sum(v*z**j for j,v in enumerate(coeff)),z)
        print("q",Q,": nonnegative-root intervals",
              p.intervals(inf=0, eps=sp.Rational(1,10)))
```
