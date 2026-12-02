```python
from math import comb
from sympy import ZZ
from sympy.polys.rings import ring

R, u, b = ring("u,b", ZZ)
q = 2 + u
zero, one = R.zero, R.one
G = [[one]]
P = [[one]]

def gauss(n, j):
    return G[n][j] if 0 <= j <= n else zero

# Props. 4.6–4.7: (F*)^{-1} H* = (zeta^rev)^sgn.
# The strict upper intervals are full subspace lattices.
def upper(r, N):
    h = [zero for _ in range(r + 1)]
    h[r] = (-1)**r * one
    for j in range(1, r + 1):
        m = (-1)**(j + 1) * N[j]
        for i, c in enumerate(P[r-j]):
            v = m*c
            for t in range(j+1):
                h[i+t] += v
    assert h[-1] == zero and h[:-1] == h[-2::-1]
    return h[:-1]

def gamma(h):
    d = len(h)-1
    g = []
    rem = list(h)
    for i in range(d//2+1):
        c = rem[i]
        g.append(c)
        for t in range(d-2*i+1):
            rem[i+t] -= c*comb(d-2*i, t)
    assert not any(rem)
    return g

def disc(g):
    if len(g) == 3:
        A,B,C = g
        return B**2-4*A*C
    A,B,C,D = g  # reversed cubic A*t^3+B*t^2+C*t+D
    return B**2*C**2-4*A*C**3-4*B**3*D-27*A**2*D**2+18*A*B*C*D

def single(r, s):
    return gamma(upper(r, [gauss(r,j)-gauss(s,j) for j in range(r+1)]))

def pencil(r, k):
    return gamma(upper(r, [gauss(r,j)-k*gauss(r-1,j)+(k-1)*gauss(r-2,j)
                           for j in range(r+1)]))

def at2(f):
    return int(f.get((0,0), 0))

def cert(f):
    # Sparse polynomial: omitted coefficients are zero.
    return (max((i for i,j in f), default=-1),
            sum(c < 0 for c in f.values()), at2(f))

for r in range(1,8):
    G.append([gauss(r-1,j-1) + q**j*gauss(r-1,j) for j in range(r+1)])
    P.append(upper(r,G[r]))

g = single(5,3)
print("control r=5,s=3,q=2:", list(map(at2,g)), at2(disc(g)), flush=True)
assert at2(disc(g)) == 6469684

for r in (6,7):
    print("r =",r,"; certificates = (degree in q-2, #negative coefficients, constant)")
    for s in range(1,r):
        g = single(r,s)
        print("single s =",s, "gamma(q=2) =",list(map(at2,g)),
              "discriminant certificate =",cert(disc(g)))
    left,right = pencil(r,1),pencil(r,q-1)
    assert left == single(r,r-1)
    # By affinity in k, every interior gamma is positively proportional
    # to left + b*right, b=(k-1)/(q-1-k). Check right separately.
    D = disc([a+b*c for a,c in zip(left,right)])
    m = 2 if r == 6 else 4
    print("pencil, coefficients of b^i in homogeneous endpoint discriminant:")
    for i in range(m+1):
        f = R.from_dict({(j,0):c for (j,t),c in D.items() if t == i})
        print(i,cert(f))
        if i == m:
            assert f == disc(right)
    print("gamma coefficient positivity at both pencil endpoints:",
          all(v >= 0 for g in (left,right) for p in g for v in p.values()),
          flush=True)
```
