```python
from functools import cache
from math import prod
from sympy.polys.rings import ring
from sympy.polys.domains import ZZ

# Direct polynomial arithmetic: no interpolation or sampling of q.
R, z, u, v = ring("z,u,v", ZZ)
q = z + 2
X = q**5 + u
Y = X + v

@cache
def G(d, i):
    if not 0 <= i <= d:
        return R.zero
    if i == 0 or i == d:
        return R.one
    return G(d-1, i-1) + q**i * G(d-1, i)

P, W = {}, {}
for r in range(6):
    for k in range(min(r, 2)+1):
        for a in range(r-k+1):
            b = r-k-a
            p = [R.one if r == 0 else R.zero, R.zero, R.zero]
            for (h,i,j), f in P.items():
                if h > k or i > a or j > b or h+i+j >= r:
                    continue
                d = r-h-i-j
                N = G(k,h)*G(a,i)*G(b,j)*q**((k-h)*(i+j))
                for e in range(3):
                    p[e] = p[e] - N*sum(f[max(0,e-d):e+1], R.zero)
            P[k,a,b] = p
            t = [-sum(p[max(0,e-(5-r)):e+1], R.zero) for e in range(3)]
            g0, g1 = t[0], t[1]-5*t[0]
            local = (g0, g1, t[2]-10*g0-3*g1)
            w = W.setdefault((a,b), [R.zero]*3)
            N = G(2,k)*q**((2-k)*(a+b))
            for e in range(3):
                w[e] = w[e] + N*local[e]

def numerators(V):
    f = [R.one]
    for j in range(5):
        f.append(f[-1]*(V-q**j))
    return f

A, B = numerators(X), numerators(Y)
scaled = [R.zero]*3
fixed = [R.zero]*3
for (a,b), w in W.items():
    # T_i=|GL(i,q)|. This factor is T_5/(T_a*T_b) in Z[q].
    factor = q**(a*b)*G(a+b,a)
    for i in range(a+b,5):
        factor = factor*q**i*(q**(i+1)-1)
    mult = A[a]*B[b]*factor
    mult_fixed = G(5,a)*G(12,b)
    for e in range(3):
        scaled[e] = scaled[e] + mult*w[e]
        fixed[e] = fixed[e] + mult_fixed*w[e]

L2 = prod(32-2**j for j in range(5))
assert [p.get((0,0,0),0) for p in scaled] == [
    L2*h for h in (1005905920,12669438536,12957588390)]
a,b,c = scaled
D = b*b-4*a*c
E = 3*b*b-16*a*c  # L^2 (4D_unscaled - gamma_1^2)
for label,p in zip(("L*g0","L*g1","L*g2","L^2*D","L^2*(4D-g1^2)"),
                   (*scaled,D,E)):
    print(label, "positive, negative, max z-degree, constant:",
          sum(h>0 for h in p.values()), sum(h<0 for h in p.values()),
          max(i for i,j,k in p), p.get((0,0,0),0))
print("E: (nonzero, negative) by total u,v degree 0..10:",
      [(sum(j+k==s for i,j,k in E),
        sum(j+k==s and h<0 for (i,j,k),h in E.items())) for s in range(11)])

a,b,c = fixed
def leading(p):
    assert all(j==k==0 for i,j,k in p)
    d = max(i for i,j,k in p)
    return d,p[d,0,0]
print("m=5,n=12, (q-degree, leading coefficient) for g0,g1,g2,D,4D-g1^2:",
      [leading(p) for p in (a,b,c,b*b-4*a*c,3*b*b-16*a*c)])
```
