```python
from functools import cache
from itertools import product, combinations_with_replacement
from math import comb
from collections import defaultdict
import sympy as sp
from sympy.polys.rings import ring

R, q = ring("q", sp.ZZ)
O, I = R.zero, R.one

@cache
def gb(n, k):
    if not 0 <= k <= n:
        return O
    if k == 0 or k == n:
        return I
    return gb(n-1, k-1) + q**k * gb(n-1, k)

def line_one_basis(r, deleted):
    # The two-point line adds a coloop. After deleting the gluing point,
    # neither {p} nor {p,coloop} is spanned by its remaining elements.
    h = (r-1)//2
    types = sorted((v for v in product(range(2), range(r), range(2))
                    if sum(v)<r and not (deleted and v[0]==1 and v[1]==0)),
                   key=sum)
    F, C = {}, {}
    for e,i,j in types:
        f = [O]*(h+1)
        if e+i+j == 0:
            f[0] = I
        for (l,k,m), g in F.items():
            if l<=e and k<=i and m<=j:
                d = e+i+j-l-k-m
                w = (-1)**(d+1) * gb(i,k)*q**((e-l)*k)
                for s in range(h+1):
                    f[s] += w*sum(g[max(0,s-d):s+1], O)
        F[e,i,j] = f
        c = C.setdefault(i, [O]*(h+1))
        d = r-e-i-j
        w = (-1)**(d+1)*q**((1-e)*i)
        for s in range(h+1):
            c[s] += w*sum(f[max(0,s-d+1):s+1], O)
    for c in C.values():
        for s in range(h+1):
            for k in range(s+1,h+1):
                c[k] -= comb(r-1-2*s,k-s)*c[s]
    return C

def cubic(g):
    d,c,b,a = g
    return b*b*c*c-4*a*c**3-4*b**3*d-27*a*a*d*d+18*a*b*c*d

def shifted(p):
    z = defaultdict(int)
    for (i,), c in p.items():
        for j in range(i+1):
            z[j] += int(c)*comb(i,j)*2**(i-j)
    return z

for deleted in (False,True):
    C = line_one_basis(7,deleted)
    G = [sum((gb(5,i)*c[s] for i,c in C.items()), O) for s in range(4)]
    D = shifted(cubic(G))
    print("m=1, rank 7, deleted",deleted, "G at q=2",
          [shifted(p)[0] for p in G], "disc constant, #positive, #negative",
          D[0], sum(v>0 for v in D.values()), sum(v<0 for v in D.values()))
    C = line_one_basis(6,deleted)
    # Write a=4+n and expand in [n:k]_q.
    P = defaultdict(lambda: [O,O,O])
    for i,c in C.items():
        for k in range(max(0,i-4),i+1):
            w = gb(4,i-k)*q**(k*(4-i+k))
            for s in range(3):
                P[k][s] += w*c[s]
    D = defaultdict(lambda: O)
    for i,j in combinations_with_replacement(P,2):
        f,g = P[i],P[j]
        w = (1 if i==j else 2)*(f[1]*g[1]-2*(f[0]*g[2]+f[2]*g[0]))
        for s in range(max(i,j), i+j+1):
            D[s] += w*gb(s,i)*gb(i,i+j-s)*q**((s-i)*(s-j))
    rows = {k:shifted(p) for k,p in D.items() if p}
    vals = [c for row in rows.values() for c in row.values()]
    print("m=1, all rank-6 truncations a>=4, deleted",deleted,
          "base constant, #Gaussian terms, #positive, #negative",
          rows[0][0],len(rows),sum(v>0 for v in vals),sum(v<0 for v in vals))

# Independently recover the sample polynomials using chi, twist, reduction
# and triangular inversion directly, not the A^{-1}B recurrence.
@cache
def gaussian(n,k,Q):
    if k==0 or k==n:
        return 1
    return gaussian(n-1,k-1,Q)+Q**k*gaussian(n-1,k,Q)

def direct(a,b,Q,T,deleted):
    V = sorted((v for v in product(range(2),range(a+1),range(b+1))
                if not (deleted and v[0]==1 and v[1]==0 and
                        (v[2]==0 or (b==1 and T==1)))), key=sum)
    N = len(V)
    def entry(u,v):
        l,i,j = u
        e,h,k = v
        if l>e or i>h or j>k:
            return 0
        return gaussian(h,i,Q)*gaussian(k,j,T)*Q**((e-l)*i)*T**((e-l)*j)
    Z = sp.Matrix([[entry(u,v) for v in V] for u in V])
    mu = Z.inv()
    def value(x):
        # chi^rev = mu^rev * zeta
        revmu = sp.Matrix(N,N,lambda i,j: mu[i,j]*x**(sum(V[j])-sum(V[i]))
                          if mu[i,j] else 0)
        K = revmu*Z
        Hrow = [sp.S.One]
        for j in range(1,N):
            Hrow.append(sum(Hrow[i]*(-1)**(sum(V[j])-sum(V[i])) *
                            K[i,j]/(x-1) for i in range(j)))
        return Hrow[-1]
    x = sp.Symbol("x")
    r = 1+a+b
    H = sp.Poly(sp.interpolate([(s,value(s)) for s in [0,*range(2,r+1)]], x), x)
    assert H.eval(-2)==value(-2)
    g = []
    for k in range((r-1)//2+1):
        g.append(H.nth(k)-sum(c*comb(r-1-2*j,k-j) for j,c in enumerate(g)))
    return list(reversed(H.all_coeffs())),g

for T in (1,4):
    for deleted in (False,True):
        h,g = direct(5,1,2,T,deleted)
        print("direct definitions: q=2, m=",T, "deleted",deleted,
              "H ascending",h,"G ascending",g,"disc",cubic(g))
```
