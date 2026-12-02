```python
from itertools import product
from math import comb, prod
import sympy as sp

def block_model(r, c):
    f = [0 if j == 0 else c if j.bit_count() == 1 else
         r-1 if j.bit_count() == 2 and j != 12 else r for j in range(16)]
    assert all(f[i] <= f[i | j] and f[i]+f[j] >= f[i | j]+f[i & j]
               for i, j in product(range(16), repeat=2))
    rank = {a: min(f[j]+sum(a[i] for i in range(4) if not (j >> i) & 1)
                   for j in range(16)) for a in product(range(c+1), repeat=4)}
    flats = sorted((a for a in rank if all(
        rank[a[:i]+(v+1,)+a[i+1:]] > rank[a] for i, v in enumerate(a) if v < c)),
        key=rank.get)
    ranks = [rank[a] for a in flats]
    incoming = [[(j, ranks[i]-ranks[j],
                  tuple((k, u, v-u) for k, (u, v) in enumerate(zip(a, b)) if u < v < c))
                 for j, a in enumerate(flats[:i]) if all(u <= v for u, v in zip(a, b))]
                for i, b in enumerate(flats)]
    print("rank, cap, flat types by rank:", r, c, [ranks.count(i) for i in range(r+1)])

    def gamma(ns):
        factors = {(k,u,h): comb(n-u,h) for k,n in enumerate(ns)
                   for u in range(c) for h in range(1,c-u)}
        F = [[1]]
        for i in range(1,len(flats)):
            b = ranks[i]
            by_gap = {}
            for j,d,key in incoming[i]:
                w = prod(factors[t] for t in key)
                row = by_gap.setdefault(d,[0]*(b-d+1))
                for h,v in enumerate(F[j]):
                    row[h] += w*v
            p = [0]*(b+1)
            for d,row in by_gap.items():
                sign = (-1)**(d+1)
                for h,v in enumerate(row):
                    for t in range(h,h+d+1):
                        p[t] += sign*v
            F.append(p)
        # Proposition 4.6 computed orbit sums of F*; use both identities of 4.7.
        H = [0]*(r+1)
        xH = [0]*(r+1)
        for p,q in zip(F,ranks):
            d = r-q
            for j,v in enumerate(p):
                H[j+d] += (-1)**d*v
                xH[j] += (-1)**d*v
        assert H[-1] == 0 and H[:-1] == H[-2::-1] and xH == [0]+H[:-1]
        g = []
        for j in range((r-1)//2+1):
            g.append(H[j]-sum(v*comb(r-1-2*i,j-i) for i,v in enumerate(g)))
        return tuple(g)
    return gamma

def differences(vals):
    out = []
    while vals:
        out.append(vals[0])
        vals = [b-a for a,b in zip(vals,vals[1:])]
    return out

s,t = sp.symbols("s t")
def falling_basis(var,d):
    return [sp.Poly(prod(var-h for h in range(i)),s,t,domain=sp.QQ)/sp.factorial(i)
            for i in range(d+1)]

def certificate(r,c,paired):
    run = block_model(r,c)
    D = 2*(c-1)
    T = D if paired else 0
    grid = [[run((c+i,c+i,c+j,c+j)) for j in range(T+1)] for i in range(D+1)]
    Sbase = [sp.Poly(p,s,t,domain=sp.QQ) for p in falling_basis(s,D)]
    Tbase = [sp.Poly(p,s,t,domain=sp.QQ) for p in falling_basis(t,T)]
    g = []
    for k in range(len(grid[0][0])):
        rows = [differences([v[k] for v in row]) for row in grid]
        p = sp.Poly(0,s,t,domain=sp.QQ)
        for j in range(T+1):
            for i,v in enumerate(differences([row[j] for row in rows])):
                p += v*Sbase[i]*Tbase[j]
        g.append(p)
    a,b = 17, 0 if not paired else 23
    assert tuple(p.eval({s:a,t:b}) for p in g) == run((c+a,c+a,c+b,c+b))
    print("base gamma:",grid[0][0])
    if not paired:
        print("gamma in s=N-3:",[p.as_expr() for p in g])
    if len(g)==3:
        A,B,C = g
        disc = B**2-4*A*C
    else:
        A,B,C,D3 = g
        disc = B**2*C**2-4*A*C**3-4*B**3*D3-27*A**2*D3**2+18*A*B*C*D3
    for name,p in zip([f"g{i}" for i in range(len(g))]+["disc"],g+[disc]):
        vals = p.coeffs()
        print(name, "total degree, #terms, #negative, smallest nonzero coeff, constant:",
              p.total_degree(),len(vals),sum(int(v<0) for v in map(float,vals)),
              min(vals), p.nth(0,0))
    if not paired:
        print("quadratic discriminant in s:",disc.as_expr())

certificate(6,3,False)
certificate(7,4,True)
```
