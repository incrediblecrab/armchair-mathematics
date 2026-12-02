```python
from functools import cache
from math import comb
from sympy import ZZ, Poly, Rational, symbols, oo
from sympy.polys.rings import ring

# Compute directly from mu, chi, and the convolution inverse in Definition 2.4.
# Coefficients in x are stored in ascending order.
def incidence_gamma(r, R, q, counts):
    @cache
    def G(n, j):
        if j < 0 or j > n:
            return R.zero
        if j == 0 or j == n:
            return R.one
        return G(n-1, j-1) + q**j * G(n-1, j)

    upper = [[R.one]]
    for d in range(1, r+1):
        N = counts(G) if d == r else [G(d,j) for j in range(d+1)]
        M = [R.one]  # M[j] = sum of bottom Mobius numbers over rank-j flats
        H = [R.zero for _ in range(d)]
        for j in range(1, d+1):
            numerator = [N[j]] + [M[i]*G(d-i,j-i) for i in range(1,j)]
            M.append(-sum(numerator, R.zero))
            # The numerator of sum chi^rev is numerator + [M[j]].
            # Divide by x-1 using prefix sums, then apply the rank sign.
            prefix = R.zero
            for i, c in enumerate(numerator):
                prefix = prefix + c
                k = (-1)**(j+1) * prefix
                for l, h in enumerate(upper[d-j]):
                    H[i+l] = H[i+l] + k*h
        assert H == H[::-1]
        upper.append(H)

    g = []
    for i in range((r-1)//2+1):
        g.append(H[i] - sum((g[j]*comb(r-1-2*j,i-j) for j in range(i)), R.zero))
    assert all(H[i] == sum((g[j]*comb(r-1-2*j,i-j)
                            for j in range(len(g)) if 0 <= i-j <= r-1-2*j),
                           R.zero) for i in range(r))
    return g

def discriminant(g):
    if len(g) == 3:
        A,B,C = g
        return B**2 - 4*A*C
    A,B,C,D = g
    return B**2*C**2 - 4*A*C**3 - 4*B**3*D - 27*A**2*D**2 + 18*A*B*C*D

def profile(D):
    return max(map(sum,D)), len(D), min(D.values()), D.get((0,)*D.ring.ngens,0)

R,t = ring("t", ZZ)
for m in range(2,6):
    g = incidence_gamma(7,R,2+t,lambda G: [G(7,j)-G(m,j) for j in range(8)])
    print("incidence single",m,"discriminant",profile(discriminant(g)),
          "least nonzero coefficient of each shifted gamma entry", [min(f.values()) for f in g])

R,u,v = ring("u,v",ZZ)
def counts(G):
    a,b = 2+u,2+v
    return [sum((c*d*G(6-i-l,j) for i,c in enumerate((1,-a,a-1))
                 for l,d in enumerate((1,-b,b-1))),R.zero) for j in range(7)]
g = incidence_gamma(6,R,5+u+v,counts)
D = discriminant(g)
print("incidence pencils discriminant",profile(D),
      "least nonzero coefficient of each shifted gamma entry", [min(f.values()) for f in g])

# At fixed p=5+2h, let u run from 0 to h, v=2h-u.
# D is quadratic in u*v, so L=(dD/du)/(v-u) is affine in u*v.
L = (D.diff(u)-D.diff(v)).exquo(v-u)
curvature = (L.diff(u)-L.diff(v)).exquo(v-u)
assert curvature.diff(u) == curvature.diff(v)
h = symbols("h")
def ray(F, i, j):
    return Poly.from_dict({(k,):sum(c*i**a*j**b for (a,b),c in F.items() if a+b==k)
                           for k in range(1+max(map(sum,F)))}, h, domain=ZZ)
for label,F in [("slope at a=2",ray(L,0,2)),
                ("slope at a=b",ray(L,1,1)),
                ("balanced minus endpoint",ray(D,1,1)-ray(D,0,2))]:
    print(label, "isolators in h>=0",F.intervals(inf=0,sup=oo,eps=Rational(1,1000)),
          "sign at h=1",int(F.eval(1)>0) if F.eval(1)>0 else str(F.eval(1).compare(0)),
          "sign at infinity","+" if F.LC()>0 else "-")
```
