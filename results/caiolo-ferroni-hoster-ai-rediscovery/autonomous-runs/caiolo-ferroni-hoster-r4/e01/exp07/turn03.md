```python
from functools import cache
from sympy import ZZ, Poly, Rational, isprime
from sympy.polys.rings import ring

# Fix p=5+2h. Write a=2+u, b=2+v, u+v=2h, w=uv.
# Then 0 <= w <= h^2, increasing as u runs from 0 to h.
R, h = ring("h", ZZ)
p = 5+2*h

@cache
def G(n,j):
    if j<0 or j>n:
        return R.zero
    if j==0 or j==n:
        return R.one
    return G(n-1,j-1)+p**j*G(n-1,j)

def gamma(w):
    s, k = p-1, 4+4*h+w  # a+b, ab
    N = [G(6,j)-2*G(4,j)+G(2,j)
         +s*(-G(5,j)+G(4,j)+G(3,j)-G(2,j))
         +k*(G(4,j)-2*G(3,j)+G(2,j)) for j in range(6)]
    beta = [R.one]
    for mask in range(1,32):
        ranks = [j for j in range(1,6) if mask & (1<<(j-1))]
        f = N[ranks[0]]
        for i,j in zip(ranks,ranks[1:]):
            f *= G(6-i,j-i)
        beta.append(f)
    for bit in (1,2,4,8,16):
        for mask in range(32):
            if mask & bit:
                beta[mask] = beta[mask]-beta[mask^bit]
    return [sum((beta[31^S] for S in range(16)
                 if S.bit_count()==i and not S&(S<<1)), R.zero) for i in range(3)]

g0 = gamma(0)
e = [a-b for a,b in zip(gamma(1),g0)]
assert gamma(2) == [a+2*b for a,b in zip(g0,e)]
# The quadratic-gamma discriminant is A+B*w+C*w^2.
A = g0[1]**2-4*g0[0]*g0[2]
B = 2*g0[1]*e[1]-4*(g0[0]*e[2]+g0[2]*e[0])
C = e[1]**2-4*e[0]*e[2]
E = B+2*C*h**2
M = B+C*h**2  # (balanced minus endpoint)/h^2

def to_poly(f):
    return Poly.from_dict(dict(f),h.as_expr(),domain=ZZ)

for label,f in [("slope at endpoint",B),("slope at balance",E),
                ("curvature / 2",C),("balance-endpoint / h^2",M)]:
    F = to_poly(f)
    intervals = F.intervals(inf=0, eps=Rational(1,1000))
    print(label, "degree", F.degree(), "nonnegative roots", intervals,
          "value at h=0", F.eval(0), "leading coefficient", F.LC())

Ap,Bp,Cp = map(to_poly,(A,B,C))
for hh in range(50):
    pp = 5+2*hh
    if not isprime(pp):
        continue
    aa,bb,cc = (int(f.eval(hh)) for f in (Ap,Bp,Cp))
    candidates = {0,hh}
    if cc>0 and bb<0<bb+2*cc*hh**2:
        lo,hi = 0,hh
        while hi-lo>1:
            mid = (lo+hi)//2
            if bb+2*cc*mid*(2*hh-mid)<0:
                lo=mid
            else:
                hi=mid
        candidates.update((lo,hi))
    def D(u):
        w = u*(2*hh-u)
        return aa+bb*w+cc*w*w
    minimum = min(map(D,candidates))
    minimizers = [2+u for u in sorted(candidates) if D(u)==minimum]
    assert minimum==min(D(u) for u in range(hh+1))
    print("p",pp,"minimizing smaller pencil",minimizers,
          "minimum Delta",minimum if pp<=13 else ("positive" if minimum>0 else minimum))
```
