```python
from functools import cache
from itertools import product
from math import comb
import sympy as sp
from sympy.polys.rings import ring

R, u, v = ring("u,v", sp.QQ)
one, zero = R.one, R.zero

def gauss(n, z):
    G = [[one]]
    for h in range(1, n+1):
        p = G[-1]
        G.append([one]+[p[j-1]+z**j*p[j] for j in range(1,h)]+[one])
    return G

def gamma(a,b,q,s):
    G,J = gauss(a,q),gauss(b,s)
    K = a+b-1
    N = []
    for h in range(b+1):
        n = sum((s**j for j in range(h)),zero)
        c = [one]
        for k in range(1,K+1):
            c.append((c[-1]*(n-k+1)).quo_ground(sp.QQ(k)))
        N.append([c[k]-sum((J[h][d]*N[d][k] for d in range(h)),zero)
                  for k in range(K+1)])

    # Normalized geometric sum B_e(t) = sum_l (-t)^l binom(e-l,l).
    # F uses e=corank, H uses e=corank-1 after the last shift cancels.
    def step(r,low,chow=False):
        z = [zero]*((r-int(chow))//2+1)
        for k,n,L in low:
            d = r-k
            assert d > 0
            e = d-int(chow)
            for j,c in enumerate(L):
                w = n*c
                for l in range(e//2+1):
                    h = j+l
                    z[h] = z[h]+w*((-1)**(d+1+l)*comb(e-l,l))
        return z

    @cache
    def proper(i,k):
        if i+k == 0:
            return [one]
        return step(i+k, ((j+l,G[i][j]*comb(k,l),proper(j,l))
                          for j in range(i+1) for l in range(k+1)
                          if (j,l)!=(i,k)))

    full = []
    for h in range(b+1):
        low = [(a+j,J[h][j],full[j]) for j in range(h)]
        for i in range(a):
            for k in range(h+a-i):
                n = G[a][i]*sum((J[h][j]*N[j][k]
                                 for j in range(max(0,k+i-a+1),min(k,h)+1)),zero)
                if n:
                    low.append((i+k,n,proper(i,k)))
        if h == b:
            return step(a+h,low,True)
        full.append(step(a+h,low))

# Compact exact (3,3) discriminant representation: Delta = B^2-4AC,
# with A,B,C displayed in the unshifted q power basis.
su,sv = sp.symbols("u v")
g33 = gamma(3,3,u,v)
for label,p in zip("ABC",g33):
    cs = sp.Poly(p.as_expr(),su).all_coeffs()[::-1]
    print(label, "coefficients of q^0..q^3 (v denotes s):",
          [str(sp.factor(c)) for c in cs],flush=True)

# Coefficientwise upper bounds, valid simultaneously for all q,s>=2.
# If N_m <= U*D_m for every shifted monomial m, then N/D <= U.
for a,b in product((3,4,5),repeat=2):
    g = gamma(a,b,2+u,2+v)
    assert all(p.get((0,0),0)>0 and min(p.values())>0 for p in g)
    if (a,b)==(3,3):
        for p,shifted in zip(g33,g):
            assert sum((c*(2+u)**i*(2+v)**j for (i,j),c in p.items()),zero)==shifted
    bounds = []
    for i in range(1,len(g)-1):
        den,num = g[i]**2,4*g[i-1]*g[i+1]
        assert set(num)<=set(den)
        ratio,mon = max((c/den[m],m) for m,c in num.items())
        bounds.append((ratio,i,mon))
    U,i,m = max(bounds)
    print("ranks",a,b,"uniform upper bound on all adjacent ratios:",str(U),
          "at (index,monomial)",i,m,"strictly below 1:",U<1,flush=True)
```
