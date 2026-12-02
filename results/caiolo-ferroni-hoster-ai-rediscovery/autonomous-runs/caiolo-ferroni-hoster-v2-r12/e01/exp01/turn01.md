```python
from math import comb
from functools import cache
import sympy as S
from sympy.polys.rings import ring

R, u, v = ring("u,v", S.ZZ)
one, zero = R.one, R.zero
t, x = S.symbols("t x")

@cache
def gaussian(i, k):
    if k == 0 or k == i:
        return one
    return gaussian(i-1, k-1) + u**k * gaussian(i-1, k)

P = {}
for i in range(8):
    for j in range(3):
        h = [one] + [zero] * max(0, i+j-1)
        for k in range(i+1):
            for l in range(j+1):
                d = i+j-k-l
                if d < 2:
                    continue
                weight = gaussian(i,k) * (1+v if (j,l)==(2,1) else one)
                for e, p in enumerate(P[k,l]):
                    wp = weight*p
                    for s in range(1,d):
                        h[e+s] = h[e+s] + wp
        P[i,j] = h

h = P[7,2]
rem = h[:]
g = []
for k in range(5):
    c = rem[k]
    g.append(c)
    for s in range(9-2*k):
        rem[k+s] = rem[k+s] - comb(8-2*k,s)*c
assert not any(rem) and g[0] == one

def at(f, U, V):
    return sum(int(c)*U**i*V**j for (i,j),c in f.items())

for k, f in enumerate(g):
    m = min(i for i,j in f)
    print("g", k, "lowest u term:", m,
          [(j,int(c)) for (i,j),c in sorted(f.items()) if i==m])

for m in (1,2,3,6,12,32):
    q = 2**m
    gs = [at(f,S.Rational(1,q),S.Rational(1,2)) for f in g]
    G = S.Poly.from_list(gs[::-1],t)
    sf = G.sqf_part()
    print("n=3, q=2^",m, "squarefree degree, negative Sturm count:",
          sf.degree(), sf.count_roots(-S.oo,0))
    if m == 1:
        print("unnormalized gamma coefficients:", [2*q**21*c for c in gs])
        print("H*, increasing powers:", [2*q**21*at(f,S.Rational(1,q),S.Rational(1,2)) for f in h])

# Independent check of all 24 states at (q,n)=(2,3), by H* bar(kappa)=-delta.
q,n = 2,3
K = {}
for d in range(8):
    for e in range(3):
        if not d+e:
            continue
        kap = S.prod(q**s*x-1 for s in range(d))*[1,x-1,(x-1)*((n-1)*x-1)][e]
        K[d,e] = S.Poly(kap,x).exquo(S.Poly(x-1,x))
H = {(0,0): S.Poly(1,x)}
for i in range(8):
    for j in range(3):
        if i+j:
            H[i,j] = sum((int(at(gaussian(i,k),q,0))*(n if (j,l)==(2,1) else 1)
                          * H[k,l]*K[i-k,j-l]
                          for k in range(i+1) for l in range(j+1) if (k,l)!=(i,j)),
                         S.Poly(0,x))
        scale = q**comb(i,2)*(n-1 if j==2 else 1)
        assert H[i,j] == S.Poly.from_list(
            [scale*at(f,S.Rational(1,q),S.Rational(1,n-1)) for f in P[i,j][::-1]],x)
print("direct kernel inversion agrees in all 24 states")

# Leading Hermite minors of y^4 G(1/y), with D4 multiplied by 27.
_,a,b,c,d = g
s1 = -a
s2 = a*a-2*b
s3 = -a*s2-b*s1-3*c
s4 = -a*s3-b*s2-c*s1-4*d
D2 = 4*s2-s1*s1
D3 = D2*s4-4*s3*s3+2*s1*s2*s3-s2**3
I = b*b-3*a*c+12*d
J = 72*b*d+9*a*b*c-27*c*c-27*a*a*d-2*b**3
D4 = 4*I**3-J**2

def stats(coeffs):
    z = [int(c) for c in coeffs if c]
    return (len(z),sum(c<0 for c in z),min(z),max(z))

def shifted(f, A, B):
    # Numerator at u=1/(A+z), v=1/(B+w), clearing by the separate degrees.
    du = max(i for i,j in f)
    dv = max(j for i,j in f)
    first, out = {}, {}
    for (i,j), c in f.items():
        for k in range(du-i+1):
            key = k,j
            first[key] = first.get(key,0)+int(c)*comb(du-i,k)*A**(du-i-k)
    for (k,j), c in first.items():
        for l in range(dv-j+1):
            key = k,l
            out[key] = out.get(key,0)+c*comb(dv-j,l)*B**(dv-j-l)
    return out

for name,f in zip(("D2","D3","27D4"),(D2,D3,D4)):
    dv = max(j for i,j in f)
    slice3 = {}
    for (i,j),c in f.items():
        slice3[i] = slice3.get(i,0)+int(c)*2**(dv-j)
    print(name, "bidegree", (max(i for i,j in f),dv),
          "raw (#terms,#negative,min,max)",stats(f.values()))
    print("  n=3: cleared u-polynomial valuation",min(i for i,c in slice3.items() if c),
          "stats",stats(slice3.values()))
    for B in (1,2):
        z = shifted(f,2,B)
        print("  q>=2,n>=",B+1,"shift stats",stats(z.values()),"constant",z[0,0])
```
