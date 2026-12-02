```python
from math import comb
from sympy.polys.rings import ring
from sympy import ZZ

R, s, u = ring("s,u", ZZ)
q = 2 + s
zero, one = R.zero, R.one

# Gaussian binomials at q=2+s.
G = [[one]]
def gb(n, k):
    return G[n][k] if 0 <= k <= n else zero

for n in range(1, 9):
    G.append([gb(n-1, k-1) + q**k * gb(n-1, k) for k in range(n+1)])

def solve_row(d, N, upper):
    # Top column of BH=D: H_d=(-x)^d-sum_{k<d} B_{d,k} H_k.
    p = [zero for _ in range(d)] + [(-1)**d * one]
    for k in range(d):
        scale = (-1)**(d-k+1) * N[k]
        for j, a in enumerate(upper[k]):
            for i in range(d-k+1):
                p[i+j] = p[i+j] + scale*a
    assert not p.pop() and p == p[::-1]
    return p

proj = [[one]]
for d in range(1, 8):
    proj.append(solve_row(d, G[d], proj))

def pencil_gamma(r, h):
    N = [one] + [q**(2*k)*gb(r-2, k) + h*q**(k-1)*gb(r-2, k-1)
                 for k in range(1, r)]
    p = solve_row(r, N, proj)
    g = []
    for j in range((r-1)//2+1):
        a = p[j]
        g.append(a)
        for i in range(r-2*j):
            p[i+j] = p[i+j] - a*comb(r-1-2*j, i)
    assert not any(p)
    return g

def discriminant(g):
    if len(g) == 3:
        a,b,c = g
        return b*b - 4*a*c
    a,b,c,d = g
    return b*b*c*c - 4*a*c**3 - 4*b**3*d - 27*a*a*d*d + 18*a*b*c*d

for r in (5, 6, 7, 8):
    left, right = pencil_gamma(r, 2), pencil_gamma(r, q+1)
    # This is (1+u)*gamma at h=(2+(q+1)u)/(1+u).
    # All finite u>=0 are admissible real interpolants; right is u=infinity.
    g = [a + u*b for a,b in zip(left, right)]
    disc = discriminant(g)
    m = 2*(len(g)-1)-2
    print("rank", r, "gamma(q=2,h=2)", [int(a.get((0,0),0)) for a in left],
          "disc(q=2,h=2)", disc.get((0,0),0))
    print("gamma endpoints coefficientwise strictly positive on s>=0:",
          all(a.get((0,0),0)>0 and min(a.values())>0 for a in left+right))
    for j in range(m+1):
        col = {i:int(c) for (i,k),c in disc.items() if k==j}
        print("  [u^%d]disc: degree_s=%d constant=%d negative_coeffs=%d"
              % (j, max(col,default=-1), col.get(0,0), sum(c<0 for c in col.values())))
```
