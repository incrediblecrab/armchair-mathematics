```python
from functools import cache
from math import prod, comb
from fractions import Fraction

types = [(k, a, r-k-a) for r in range(6)
         for k in range(min(r, 2)+1) for a in range(r-k+1)]

def setup(q):
    @cache
    def G(d, i):
        if not 0 <= i <= d:
            return 0
        if i == 0 or i == d:
            return 1
        return G(d-1, i-1) + q**i * G(d-1, i)

    # P_v=(-1)^rank(v) F*_{0v}, truncated modulo x^3 (Prop. 4.6).
    P, weights = {}, {}
    for k, a, b in types:
        r = k+a+b
        p = [int(r == 0), 0, 0]
        for (h, i, j), lower in P.items():
            d = r-h-i-j
            if h > k or i > a or j > b or d <= 0:
                continue
            N = G(k,h)*G(a,i)*G(b,j)*q**((k-h)*(i+j))
            for e in range(3):
                p[e] -= N * sum(lower[max(0,e-d):e+1])
        P[k,a,b] = p

        # Combining Props. 4.6 and 4.7 at the rank-six top:
        # H* = -sum_v N_v P_v (1+x+...+x^(5-r)).
        t = [-sum(p[max(0,e-(5-r)):e+1]) for e in range(3)]
        g0 = t[0]
        g1 = t[1]-5*g0
        g2 = t[2]-10*g0-3*g1
        w = weights.setdefault((a,b), [0,0,0])
        for e, val in enumerate((g0,g1,g2)):
            w[e] += val*G(2,k)*q**((2-k)*(a+b))
    return weights

def disc(g):
    return g[1]**2 - 4*g[0]*g[2]

def grid(q, hi):
    weights = setup(q)
    T = [prod(q**a-q**j for j in range(a)) for a in range(6)]
    rows = {m:[prod(q**m-q**j for j in range(a))//T[a]
               for a in range(6)] for m in range(5,hi+1)}
    best = None
    for m in rows:
        for n in range(m,hi+1):
            g = [0]*3
            for (a,b),w in weights.items():
                v = rows[m][a]*rows[n][b]
                for e in range(3):
                    g[e] += v*w[e]
            D = disc(g)
            assert min(g) > 0
            if q == 2 and (m,n) in ((5,5),(5,6),(5,9)):
                print("sample q,m,n,gamma,D:", q,m,n,g,D)
            if D < 0:
                print("COUNTEREXAMPLE q,m,n,gamma,D:", q,m,n,g,D)
                raise SystemExit
            if best is None or D*best[1] < best[0]*g[1]**2:
                best = (D,g[1]**2,m,n)
    return best

best = None
qs = (2,3,4,5,7,8,9,11,13,16,19,23,27,32,49,64,81,125,256,1024)
for q in qs:
    D, den, m, n = grid(q,35)
    if best is None or D*best[1] < best[0]*den:
        best = D,den,q,m,n
print("grid count:",len(qs)*31*32//2,
      "min D/g1^2 at q,m,n:",best[2:],
      "exact:",Fraction(best[0],best[1]))

def shifted_D(q):
    # Compute L^2 D at X=q^5+u, Y=q^5+u+v, L=|GL(5,q)|.
    T = [prod(q**a-q**j for j in range(a)) for a in range(6)]
    L = T[5]
    polys = [[1]]
    for j in range(5):
        old = polys[-1]
        z = q**5-q**j
        polys.append([z*x+y for x,y in zip(old+[0],[0]+old)])
    g = [{} for _ in range(3)]
    for (a,b),w in setup(q).items():
        scale, rem = divmod(L,T[a]*T[b])
        assert rem == 0
        for i,ci in enumerate(polys[a]):
            for j,cj in enumerate(polys[b]):
                val = scale*ci*cj
                for e in range(3):
                    g[e][i,j] = g[e].get((i,j),0)+val*w[e]
    D = {}
    for s,t,mult in ((1,1,1),(0,2,-4)):
        for (i,j),c in g[s].items():
            for (k,l),d in g[t].items():
                key = i+k,j+l
                D[key] = D.get(key,0)+mult*c*d
    out = {}
    for (i,j),c in D.items():
        for k in range(j+1):
            key = i+j-k,k
            out[key] = out.get(key,0)+c*comb(j,k)
    if q == 2:
        print("q=2 shifted constant / L^2:",out[0,0]//L**2)
    return out

# Each coefficient of L*g has q-degree <=25+25+1+10+10=71:
# L/(T_a*T_b), shifted numerator, [2 k], lifts, and lower flags.
# Thus finite differences beyond order 142 must vanish for L^2*D.
ds = [shifted_D(q) for q in range(2,147)]
bad = []
nonzero = 0
degree = 0
for key in sorted(ds[0]):
    row = [d[key] for d in ds]
    for j in range(len(row)):
        if row[0]:
            degree = max(degree,j)
            nonzero += 1
        if row[0] < 0:
            bad.append((key,j))
        if not any(row):
            break
        row = [y-x for x,y in zip(row,row[1:])]
print("shifted monomials, nonzero Newton coefficients, max degree, negative coefficients:",
      len(ds[0]), nonzero, degree, len(bad))
print("first negative (u,v exponents; difference order):",bad[:20])
print("negative monomials at q=2,3,10,146:",
      [sum(v<0 for v in ds[i].values()) for i in (0,1,8,144)])
```
