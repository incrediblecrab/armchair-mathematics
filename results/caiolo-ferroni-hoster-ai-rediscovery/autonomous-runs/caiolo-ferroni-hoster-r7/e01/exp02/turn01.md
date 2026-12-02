```python
from math import comb
import sympy as sp
from sympy.polys.rings import ring

R, u, v = ring("u,v", sp.ZZ)
q, m = u + 2, v + 2
zero, one = R.zero, R.one
t = sp.symbols("t")

def gamma(k, rank):
    gauss = [[one]]
    for n in range(1, k + 1):
        prev = gauss[-1]
        gauss.append([one] + [prev[j-1] + q**j * prev[j]
                              for j in range(1, n)] + [one])
    flats = sorted(((i, b) for i in range(k + 1) for b in range(3)
                    if i + b < rank), key=lambda f: (sum(f), f))
    flats.append(None)  # unique top, also in the untruncated case
    ranks = [sum(f) if f is not None else rank for f in flats]
    n = len(flats)
    Z = [[zero for _ in flats] for _ in flats]
    for a, f in enumerate(flats):
        Z[a][a] = one
        for h in range(a + 1, n):
            if flats[h] is None:
                Z[a][h] = one
            else:
                i, b = f
                j, c = flats[h]
                if i <= j and b <= c:
                    Z[a][h] = gauss[k-i][j-i] * (m if (b,c) == (0,1) else one)
    mu = [[zero for _ in flats] for _ in flats]
    for a in range(n):
        mu[a][a] = one
        for h in range(a + 1, n):
            mu[a][h] = -sum((mu[a][z]*Z[z][h] for z in range(a,h)), zero)
    W = [[(-p if (ranks[h]-ranks[a]) % 2 else p) for h,p in enumerate(row)]
         for a,row in enumerate(mu)]
    H = []
    for h in range(n):
        p = [W[0][h]] + [zero] * max(0, ranks[h]-1)
        for a in range(h):
            d = ranks[h] - ranks[a]
            if d >= 2 and W[a][h]:
                for j, c in enumerate(H[a]):
                    z = c * W[a][h]
                    for s in range(1, d):
                        p[j+s] += z
        H.append(p)
    p = H[-1][:]
    G = []
    for j in range((rank-1)//2 + 1):
        c = p[j]
        G.append(c)
        for s in range(rank-2*j):
            p[j+s] -= c * comb(rank-1-2*j, s)
    assert not any(p) and all(f.degree(v) <= 1 for f in G)
    return G

def ev(f, Q, M):
    return sum(int(c)*(Q-2)**a*(M-2)**b for (a,b),c in f.items())

def variations(G, Q, M):
    coeff = [ev(f,Q,M) for f in G]
    P = sp.Poly.from_list(coeff[::-1], t, domain=sp.QQ)
    S = P.exquo(sp.gcd(P,P.diff()))
    seq = S.sturm()
    def var(vals):
        signs = [sp.sign(z) for z in vals if z != 0]
        return sum(a != b for a,b in zip(signs, signs[1:]))
    return coeff, S.degree(), (var([p.LC()*(-1)**p.degree() for p in seq]),
                               var([p.eval(0) for p in seq]))

def summary(f):
    cs = list(map(int,f.values()))
    return (len(cs), sum(c<0 for c in cs), min(cs,default=0), int(f.get((0,0),0)))

G6 = gamma(6,6)
G9 = gamma(7,9)
print("Columns below: term count, negative count, smallest nonzero coefficient, constant; variables u=q-2, v=m-2")
print("G6 coefficient summaries:", [summary(f) for f in G6])
print("G9 coefficient summaries:", [summary(f) for f in G9])
C,B,A = G6
D6 = B*B - 4*A*C
print("D6 by power of m-2:", [summary(R.from_dict({(a,0):c for (a,b),c in D6.items() if b==j})) for j in range(3)])
print("D6 at q=2, ascending powers of m-2:", [int(D6.get((0,j),0)) for j in range(3)])
E,D,C,B,A = G9
I = 12*A*E - 3*B*D + C*C
J = 72*A*C*E + 9*B*C*D - 27*A*D*D - 27*B*B*E - 2*C**3
disc27 = 4*I**3 - J**2
print("27*quartic discriminant:", summary(disc27), "bidegrees",disc27.degree(u),disc27.degree(v))
print("Rank 9 leading (q-degree, coefficient polynomial in m-2) by gamma index:")
for f in G9:
    h = f.degree(u)
    print(h, [int(f.get((h,b),0)) for b in range(2)])
for rank,G in [(6,G6),(9,G9)]:
    for Q,M in [(2,2),(2,3),(3,3),(2**32,3)]:
        coeff,d,vs = variations(G,Q,M)
        print("rank,q,m,squarefree degree,variations:",rank,Q,M,d,vs,
              "G ascending:" if Q==2 else "", coeff if Q==2 else "")
if any(c<0 for c in disc27.values()):
    for Q in (2,3,4,5,7,8,9,11,13,16,19,23,27,32,49,64,81,125,256,1024,65536):
        for M in sorted({3,4,5,7,16,100,10000,max(3,Q),Q+1,Q**2,Q**4}):
            coeff,d,(left,right) = variations(G9,Q,M)
            if left-right < d:
                print("CANDIDATE rank 9:",Q,M,coeff,d,(left,right))
                break
        else:
            continue
        break
    else:
        print("No rank-nine candidate on fallback grid")
```
