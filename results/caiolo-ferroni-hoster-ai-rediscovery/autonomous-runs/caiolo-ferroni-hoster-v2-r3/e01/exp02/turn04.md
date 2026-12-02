```python
from functools import cache
from math import comb, factorial, prod
from sympy.polys.rings import ring
from sympy.polys.domains import ZZ

@cache
def flags(r):
    full = (1 << (r-1)) - 1
    rows = []
    for T in range(full+1):
        ranks = tuple(t for t in range(1,r) if T >> (t-1) & 1)
        w = [0]*((r-1)//2+1)
        for S in range(1 << (r-2)):
            if not (S & (S << 1) or S & T):
                w[S.bit_count()] += (-1)**((full ^ S ^ T).bit_count())
        rows.append((ranks,w))
    return rows

def gaussians(q,one):
    @cache
    def G(n,t):
        if not 0 <= t <= n: return 0*one
        if t == 0 or t == n: return one
        return G(n-1,t-1) + q**t*G(n-1,t)
    return G

def kernel_gamma(q,n,r,A):
    G = gaussians(q,1)
    Z = [[0]*(r+1) for _ in range(r+1)]
    M = [[0]*(r+1) for _ in range(r+1)]
    H = [[0]*r for _ in range(r+1)]
    H[r][0] = 1
    for i in range(r,-1,-1):
        Z[i][i] = M[i][i] = 1
        for j in range(i+1,r+1):
            Z[i][j] = 1 if j == r else A[j] if i == 0 else G(n-i,j-i)
            M[i][j] = -sum(M[i][l]*Z[l][j] for l in range(i,j))
            b = 0
            for h in range(j-i):
                b -= (-1)**(j-i)*M[i][i+h]*Z[i+h][j]
                for k in range(r-h):
                    H[i][h+k] += b*H[j][k]
    g = []
    for h in range((r-1)//2+1):
        g.append(H[0][h]-sum(a*comb(r-1-2*j,h-j) for j,a in enumerate(g)))
    return g,H[0]

for q,n,r,s,k in ((2,7,6,5,None),(2,7,7,3,None),(11,7,7,None,10)):
    G = gaussians(q,1)
    A = [1]+[(G(n,t)-G(s,t) if k is None else
               sum((-1)**j*comb(k,j)*G(7-j,t) for j in range(8-t)))
              for t in range(1,r)]
    g,H = kernel_gamma(q,n,r,A)
    assert H == H[::-1]
    gf = [0]*len(g)
    for ranks,w in flags(r):
        f = A[ranks[0]]*prod(G(n-a,b-a) for a,b in zip(ranks,ranks[1:])) if ranks else 1
        for i in range(len(g)): gf[i] += w[i]*f
    assert g == gf
    print("Definitions 2.4/3.1:",(q,n,r,s,k),"gamma",g,"H*",H,flush=True)

def stats(poly):
    values = list(poly.values())
    return (len(values),sum(v<0 for v in values),min(values),poly.get((0,)*poly.ring.ngens,0))

# Try ordinary shifted monomial coefficients, avoiding any interpolation.
R,Q,U,V = ring("Q,U,V",ZZ)
q,u,v = Q+2,U+1,V+1
d = [R.one]
for j in range(1,6): d.append(d[-1]*(q**j-1))
W = {}
for ranks,w in flags(6):
    gapden = prod((d[b-a] for a,b in zip((0,)+ranks,ranks)),start=R.one)
    factor = d[5].exquo(gapden)
    key = (ranks[0],ranks[-1]) if ranks else (0,0)
    row = W.setdefault(key,[R.zero]*3)
    for i in range(3): row[i] += w[i]*factor
for s in (0,1,2,3,4,None):
    X = [q**(6-i)*u*(v if s is None else 1)-1 for i in range(5)]
    Y = ([q**(5-i)*u-1 for i in range(5)] if s is None else
         [q**(s-i)-1 if i<=s else R.zero for i in range(5)])
    g = W[0,0].copy()
    for (t,m),w in W.items():
        if t:
            h = (prod(X[:t])-prod(Y[:t]))*prod(X[t:m])
            for i in range(3): g[i] += w[i]*h
    a,b,c = g
    for label,N,D in (("(q-1)/2",q-1,2),("q/2",q,2),("q^2/(2q+2)",q*q,2*q+2)):
        info = stats(b*N*D-a*D**2-c*N**2)
        print("rank 6:",s,label,"(nonzero, negative, minimum, constant)",info,flush=True)
        if info[1] == 0 and info[3] > 0: break

R,P,w = ring("P,w",ZZ)
p = P+11
G = gaussians(p,R.one)
num = [R.zero,R.zero]
for j in range(7):
    B = (-1)**j*(720//factorial(j))*(1+w)**(6-j)
    B *= prod(p*w-i*(1+w) for i in range(j))
    g = [R.zero]*4
    for ranks,wt in flags(7):
        f = (G(7-j,ranks[0])*prod(G(7-a,b-a) for a,b in zip(ranks,ranks[1:]))
             if ranks else int(j==0))
        for i in range(4): g[i] += wt[i]*f
    num[0] -= B*sum(a*(-2*p)**i*5**(3-i) for i,a in enumerate(g))
    num[1] += B*sum(a*(-p)**i for i,a in enumerate(g))
for label,F in zip(("-125 Gamma(-2p/5)","Gamma(-p)"),num):
    print("Vandermonde:",label,"times 720(1+w)^6:",stats(F),flush=True)
```
