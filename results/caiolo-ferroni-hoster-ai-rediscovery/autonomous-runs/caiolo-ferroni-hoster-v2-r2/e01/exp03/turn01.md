```python
from math import comb
from functools import cache
import sympy as S
from sympy.polys.rings import ring

R, p, m = ring("p,m", S.ZZ)
zero, one = R.zero, R.one

@cache
def G(n, j):
    if j < 0 or j > n:
        return zero
    if j == 0 or j == n:
        return one
    return G(n-1, j-1) + p**j * G(n-1, j)

Z = [[zero for j in range(8)] for i in range(8)]
for i in range(8):
    for j in range(i, 8):
        Z[i][j] = (G(7,j) - m*G(6,j) + (m-1)*G(5,j)
                   if i == 0 and j > 0 else G(7-i,j-i))

# Typed Mobius matrix. Its entries are sums over upper flats, not averages.
M = [[zero for j in range(8)] for i in range(8)]
for i in range(8):
    M[i][i] = one
    for j in range(i+1, 8):
        M[i][j] = -sum((M[i][k]*Z[k][j] for k in range(i,j)), zero)

# H[i] is the top-column entry of -bar(K)^(-1), in ascending x-powers.
H = [None]*8
H[7] = [one]
for i in reversed(range(7)):
    h = [zero for _ in range(7-i)]
    for j in range(i+1, 8):
        d = j-i
        K = [(-1)**d * M[i][k]*Z[k][j] for k in range(i,j+1)]
        assert sum(K, zero) == zero
        b = zero
        for ell in range(d):
            b -= K[ell]  # coefficient of x^ell in K/(x-1)
            for a, v in enumerate(H[j]):
                h[ell+a] += b*v
    H[i] = h

g = []
for k in range(4):
    g.append(H[0][k] - sum((comb(6-2*j,k-j)*g[j] for j in range(k)), zero))
for k in range(7):
    assert H[0][k] == sum((comb(6-2*j,k-j)*g[j] for j in range(4)
                            if 0 <= k-j <= 6-2*j), zero)
assert all(j <= 1 for f in g for i,j in f)

def at_m(f, y):
    return sum((int(c)*p**i*y**j for (i,j),c in f.items()), zero)

def disc(v):
    d,c,b,a = v
    return b*b*c*c - 4*a*c**3 - 4*b**3*d - 27*a*a*d*d + 18*a*b*c*d

def col(f, k):
    return {i:int(c) for (i,j),c in f.items() if j == k}

# For a univariate column f=p^v*r(p), certify the sign on p>=2
# from the integer coefficients of r(2+s).
def sign_data(f, k):
    a = col(f,k)
    if not a:
        return "identically zero"
    v, n = min(a), max(a)
    c = [sum(b*comb(i-v,j)*2**(i-v-j) for i,b in a.items() if i-v >= j)
         for j in range(n-v+1)]
    return dict(p_power=v, residual_degree=n-v, negative=sum(x<0 for x in c),
                zero=sum(x==0 for x in c), minimum=min(c), leading=c[-1])

L = [at_m(f,one) for f in g]
U = [at_m(f,p-1) for f in g]
print("Boundary m=p-1: disc and cubic leading coefficient", flush=True)
print(sign_data(disc(U),0), sign_data(U[3],0), flush=True)

# Here m is reused as a formal t: the normalized cubic corresponds to
# deletion parameter (1+(p-1)t)/(1+t), and is multiplied by 1+t.
V = [l+m*u for l,u in zip(L,U)]
D = disc(V)
print("Discriminant columns [t^k], k=0..4:")
for k in range(5):
    print(k, sign_data(D,k))
print("Gamma coefficient endpoint positivity, k=0..3:")
for k in range(4):
    print(k, sign_data(L[k],0), sign_data(U[k],0))

z = S.Symbol("z")
def specialize(f,q):
    return S.Poly.from_dict({(j,):sum(int(v)*q**i for (i,b),v in f.items() if b==j)
                             for j in {b for i,b in f}}, z, domain=S.ZZ)

for q in (2,3,5,7,11,31,101):
    v = [specialize(f,q) for f in g]
    d = disc(v)
    print("p",q,"degree in m",d.degree(),
          "discriminant roots in admissible interval",
          (d.intervals(inf=1,sup=q-1,eps=S.Rational(1,1000)) if q>2
           else int(d.eval(1)==0)),
          "sign at m=1",S.sign(d.eval(1)))
    if q <= 5:
        print("  boundary gamma", [f.eval(q-1) for f in v],
              "discriminant", d.eval(q-1))
    for j in range(1,q):
        a = [f.eval(j) for f in v]
        actual = S.Poly(sum(c*z**k for k,c in enumerate(a)),z)
        if (len(a)==4 and a[3] and d.eval(j)<0) or (
            not a[3] and actual.count_roots(-S.oo,0)<actual.sqf_part().degree()
        ):
            print("WITNESS",q,j,"gamma",a,"H", [specialize(f,q).eval(j) for f in H[0]],
                  "discriminant",actual.discriminant())
            break
```
