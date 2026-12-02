```python
from math import comb, factorial, gcd
from functools import reduce
from sympy.polys.rings import ring
from sympy import ZZ

# Search the whole admissible parameter region, not just sampled primes.
# A polynomial with nonnegative monomial coefficients and positive constant
# cannot be negative anywhere on a,b >= 0, even between integer parameters.
R, a, b = ring("a,b", ZZ)
one, zero = R.one, R.zero

def compute(r, family, p, d):
    G = [[zero for _ in range(r+1)] for _ in range(r+1)]
    for n in range(r+1):
        G[n][0] = one
        for j in range(1, n+1):
            G[n][j] = G[n-1][j] + p**(n-j)*G[n-1][j-1]

    # Propositions 4.6-4.7: (F*)^{-1} H* = (zeta^rev)^sgn.
    # H[n] is the dual Chow polynomial of the full subspace lattice of rank n.
    def solve(n, counts, H, scale=1):
        h = [zero for _ in range(n+1)]
        h[n] = (-1)**n * scale * one
        for j in range(1,n+1):
            w = (-1)**(j+1) * counts[j]
            for k, v in enumerate(H[n-j]):
                z = w*v
                for l in range(j+1):
                    h[k+l] += z
        assert h[-1] == zero and h[:-1] == h[-2::-1]
        return h[:-1]

    H = [[one]]
    for n in range(1,r):
        H.append(solve(n, G[n], H))

    scale = 1 if family == "pencil" else factorial(r-1)
    N = [zero]*(r+1)
    if family == "pencil":
        for j in range(1,r+1):
            N[j] = G[r][j] - d*G[r-1][j] + (d-1)*G[r-2][j]
    else:
        falling = [one]
        for s in range(1,r):
            falling.append(falling[-1]*(d-s+1))
        for j in range(1,r+1):
            N[j] = sum(((-1)**s*(scale//factorial(s))*falling[s]*G[r-s][j]
                        for s in range(r-j+1)), zero)
    assert N[r] == scale*one
    h = solve(r, N, H, scale)
    g = []
    for k in range((r-1)//2+1):
        g.append(h[k]-sum((v*comb(r-1-2*j,k-j) for j,v in enumerate(g)),zero))
    if len(g) == 3:
        A,B,C = g
        D = B**2-4*A*C
    else:
        A,B,C,E = g
        D = B**2*C**2-4*A*C**3-4*B**3*E-27*A**2*E**2+18*A*B*C*E
    return scale, g, D

def summary(f):
    return dict(terms=len(f), degree=max(sum(m) for m in f),
                negative=sum(c<0 for c in f.values()),
                constant=int(f.get((0,0),0)))

cases = [(6,"pencil",a+b+2,a+1,"a=d-1,b=p-d-1"),
         (7,"pencil",a+b+2,a+1,"a=d-1,b=p-d-1"),
         (7,"evaluation",a+b+7,a+6,"a=d-6,b=p-d-1")]
cases += [(7,"evaluation",a+7,d*one,f"d={d},a=p-7") for d in range(1,6)]
for r,family,p,d,domain in cases:
    scale,g,D = compute(r,family,p,d)
    print(r,family,domain,"scale",scale,flush=True)
    print("gamma negative-coefficient counts",[summary(v)["negative"] for v in g],
          "actual gamma at origin",[int(v.get((0,0),0))//scale for v in g],flush=True)
    content = reduce(gcd,D.values())
    print("disc content",content,"primitive disc",
          summary(D.quo_ground(content)),flush=True)
    if any(v<0 for v in D.values()):
        print("first negative monomials",
              sorted((m,int(v)//content) for m,v in D.items() if v<0)[:4],flush=True)
```
