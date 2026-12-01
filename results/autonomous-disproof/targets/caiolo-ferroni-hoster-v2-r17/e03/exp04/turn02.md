```python
from fractions import Fraction
from sympy.polys.rings import ring
from sympy import ZZ

# Independent seed check: build the actual lattice by principal extensions.
# Binary point v (1 <= v <= 31) occupies bit v-1.
def bit(v):
    return 1 << (v-1)

def binary_geometry():
    ranks = {0: 0}
    layer = [0]
    for d in range(5):
        nxt = set()
        for F in layer:
            members = [v for v in range(1,32) if F & bit(v)]
            for p in range(1,32):
                if F & bit(p):
                    continue
                G = F | bit(p)
                for v in members:
                    G |= bit(v ^ p)
                nxt.add(G)
        for G in nxt:
            ranks[G] = d+1
        layer = nxt
    return ranks

def extend(ranks, carrier, pbit):
    old = sorted(ranks, key=ranks.get)
    above = [G for G in old if G & carrier == carrier]
    new = {}
    for F in old:
        d = ranks[F]
        if F & carrier == carrier:
            new[F | pbit] = d
        else:
            new[F] = d
            join = next(G for G in above if F & G == F)
            if ranks[join] == d+2:
                new[F | pbit] = d+1
    return new

def kernel_inversion(ranks):
    flats = sorted(ranks, key=ranks.get)
    r = [ranks[F] for F in flats]
    N = len(r)
    up = [[j for j in range(i,N) if F & flats[j] == F]
          for i,F in enumerate(flats)]
    H = [None]*N
    H[-1] = [1]
    for i in reversed(range(N-1)):
        chi_rev = {j:[0]*(r[j]-r[i]+1) for j in up[i]}
        for u in up[i]:
            mu = 1 if u == i else -sum(chi_rev[u])
            for j in up[u]:
                chi_rev[j][r[u]-r[i]] += mu
        h = [0]*(5-r[i])
        for j in up[i][1:]:
            p = chi_rev[j]
            d = r[j]-r[i]
            assert sum(p) == 0
            suffix = 0
            for k in range(d-1,-1,-1):
                suffix += p[k+1]
                for a,v in enumerate(H[j]):
                    h[k+a] += (-1)**d * suffix * v
        assert h == h[::-1]
        H[i] = h
    return H[0]

base = binary_geometry()
for M,N in [(0,0),(1,0),(0,1),(1,1),(2,3)]:
    ranks = base
    for i,line in enumerate([bit(1)|bit(2)]*M + [bit(1)|bit(4)]*N):
        ranks = extend(ranks, line, 1 << (31+i))
    h = kernel_inversion(ranks)
    a = h[0]
    b = h[1]-4*a
    c = h[2]-6*a-2*b
    assert (a,b,c) == (1024+512*(M+N)+128*M*N,
                       3872+3136*(M+N)+1154*M*N,
                       900+888*(M+N)+450*M*N)
    print("kernel", (2,M,N), "flat counts",
          tuple(sum(d==j for d in ranks.values()) for j in range(6)),
          "H*", h, "D", b*b-4*a*c)

R,s,u,v = ring("s,u,v", ZZ)
q = s+2
def gamma(m,n):
    A = q**10 + (m+n)*q**9 + m*n*q**7
    B = (q**4*(3*q**5+5*q**4+5*q**3+5*q**2+2*q+2)
         + (m+n)*q**3*(q**2+q+1)*(3*q**4+q**3-q+2)
         + m*n*q*(7*q**6+4*q**5+1))
    C = (q**2*(q+1)**2*(q**2+1)**2
         + (m+n)*q**3*(q+1)*(2*q**4+q**2+1)
         + m*n*q*(q+1)*(2*q**5+q**4-q**3+q**2-q+1))
    return A,B,C

for offset in (0,1):
    A,B,C = gamma(u+offset,v+offset)
    num,den = 4*A*C,B**2
    assert set(num) <= set(den) and min(den.values()) > 0
    bound = max(Fraction(int(num.get(k,0)),int(d)) for k,d in den.items())
    print("m,n >=",offset,"coefficientwise bound on R",bound)
    P = B**2-9*A*C
    groups = sorted({(i,j) for k,i,j in P if i<=j})
    for i,j in groups:
        terms = {k:int(d) for (k,a,b),d in P.items() if (a,b)==(i,j)}
        print("B^2-9AC", (i,j), "s-degree range", (min(terms),max(terms)),
              "nonzero coefficients",len(terms),"minimum",min(terms.values()))
```
