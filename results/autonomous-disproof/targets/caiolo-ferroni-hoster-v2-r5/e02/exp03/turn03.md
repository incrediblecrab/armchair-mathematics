```python
from itertools import product, groupby
from functools import cache
from math import comb, prod
from collections import Counter
from fractions import Fraction
import sympy as s

S = [{1,2,3}, {3,4,5,6}, {6,7,8,9}, {1,5,9}]
d = tuple(map(len,S))
cuts = [(len(set().union(*(S[i] for i in range(4) if m>>i&1))),
         [i for i in range(4) if not (m>>i&1)]) for m in range(16)]

@cache
def rank(u):
    return min(a+sum(u[i] for i in J) for a,J in cuts)

P = sorted((u for u in product(*(range(a+1) for a in d))
            if all(rank(u[:i]+(u[i]+1,)+u[i+1:]) > rank(u)
                   for i in range(4) if u[i]<d[i])), key=lambda u:(rank(u),u))
r = list(map(rank,P))
T = len(P)-1
assert P[0]==(0,0,0,0) and P[T]==d and r[T]==9
E = [[j for j,v in enumerate(P) if i<j and all(a<=b for a,b in zip(u,v))]
     for i,u in enumerate(P)]
print("profile counts by rank", [r.count(i) for i in range(10)], flush=True)

def polynomial(n):
    V = [tuple(n[i] if a==d[i] else a for i,a in enumerate(u)) for u in P]
    Z = [[(j,r[j]-r[i],prod(comb(b,a) for a,b in zip(V[i],V[j]))) for j in row]
         for i,row in enumerate(E)]

    # A_uv=Z_uv*(-x)^gap, B_uv=Z_uv*(-1)^gap. The twisted reverse
    # kernel is A^-1 B. Definition 2.4 gives ((xA-B)/(x-1)) H*=A.
    def at(x):
        c = [(-1)**g * sum(x**k for k in range(g+1)) for g in range(10)]
        h = [1]*len(P)
        for i in reversed(range(T)):
            j,g,w = Z[i][-1]
            assert j==T
            h[i] = w*(-x)**g - sum(b*c[k]*h[j] for j,k,b in Z[i])
        return h[0]

    # Nonnegative coefficients (Theorem 4.3) are each at most H*(1).
    total = at(1)
    bits = total.bit_length()
    base = 1<<bits
    v = at(base)
    h = tuple((v>>(bits*i)) % base for i in range(9))
    assert v>>(9*bits)==0 and sum(h)==total and h==h[::-1] and h[0]>0
    return h

def variations(values):
    z = [bool(a>0) for a in values if a!=0]
    return sum(a!=b for a,b in zip(z,z[1:]))

x = s.Symbol('x')
hist, H, bad = Counter(), {}, []
for n in product(*[(a,a+1,2*a,16*a) for a in d]):
    h = H[n] = polynomial(n)
    q = s.Poly.from_list(h[::-1],x,domain=s.QQ).sqf_part()
    seq = q.sturm()
    L = variations((-1)**p.degree()*p.LC() for p in seq)
    R = variations(p.nth(0) for p in seq)
    cert = (q.degree(),L,R)
    hist[cert] += 1
    if L-R != q.degree():
        bad.append(n)
    if n in (d,tuple(16*a for a in d)) or L-R != q.degree():
        print("tuple",n,"H* ascending",h,"Sturm",cert,flush=True)

print("tested",len(H),"distinct H*",len(set(H.values())),
      "(squarefree degree,V(-inf),V(0))",dict(hist),"failures",bad,flush=True)

# Common exact sign brackets on [-1,0]; palindromicity gives reciprocal roots.
runs = []
for t in sorted({-Fraction(a,b) for b in range(1,65) for a in range(b+1)}):
    a,b = t.as_integer_ratio()
    w = [a**i*b**(8-i) for i in range(9)]
    vals = [sum(u*v for u,v in zip(h,w)) for h in H.values()]
    lo,hi = min(vals),max(vals)
    if lo>0 or hi<0:
        runs.append((1 if lo>0 else -1,t,lo,hi))
for _,run in groupby(runs,key=lambda z:z[0]):
    print("common sign, point, min/max scaled H*:",
          min(run,key=lambda z:(z[1].denominator,abs(z[1].numerator))))
```
