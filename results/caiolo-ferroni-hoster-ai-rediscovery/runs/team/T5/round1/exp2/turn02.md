```python
from math import comb, lcm, gcd
from collections import Counter
import sympy as sp

q = sp.symbols("q")
R = 14
one = sp.Poly(1, q, domain=sp.ZZ)
zero = one - one
Q = sp.Poly(q, q, domain=sp.ZZ)
C = [[one]]
for n in range(1, R+1):
    C.append([one] + [C[n-1][j-1] + Q**j*C[n-1][j] for j in range(1,n)] + [one])

# A H = B, where A=(F*)^{-1} and B_{st}=(-x)^rank(st).
# Above a nonzero flat the interval is an ordinary subspace lattice.
# The gamma polynomial of 1+x+...+x^j is U_j.
U = [[(-1)**i * comb(j-i,i) for i in range(j//2+1)] for j in range(R+1)]
G = {}
for r in range(1,R+1):
    m = (r-1)//2
    for k in range(r):
        g = [one*((-1)**(r+1)*v) for v in U[r-1]]
        for j in range(1,r):
            count = C[r][j] - (C[k][j] if j<=k else zero)
            for i, a in enumerate(G[r-j,0]):
                v = (-1)**(j+1) * count * a
                for h, b in enumerate(U[j]):
                    g[i+h] += b*v
        G[r,k] = g
        N = comb(r,2)
        assert all(p.degree() == N-i and p.LC() == comb(r-1-i,i)
                   for i,p in enumerate(g))
assert [p.eval(2) for p in G[5,4]] == [315,1879,691]

# Put u=1/q, z=t/q; certify u^N G(1/u,z/u) over 0<=u<=1/2.
# Each row is a Bernstein control polynomial in z, all with one
# common positive scale. Sign agreement at z certifies the whole interval.
def controls(r,k):
    N = comb(r,2)
    L = lcm(*(comb(N,e) for e in range(N+1)))
    columns = []
    for i,p in enumerate(G[r,k]):
        a = [0]*(N+1)
        for (d,),c in p.terms():
            e = N-i-d
            a[e] = int(c)*(L//comb(N,e))*(1<<(N-e))
        columns.append([sum(comb(j,e)*a[e] for e in range(j+1)) for j in range(N+1)])
    return list(zip(*columns))

def split(rows):
    n = len(rows)-1
    left, right = [], []
    for h in range(n+1):
        left.append(tuple(v<<(n-h) for v in rows[0]))
        right.append(tuple(v<<(n-h) for v in rows[-1]))
        rows = [tuple(a+b for a,b in zip(s,t)) for s,t in zip(rows,rows[1:])]
    return left,right[::-1]

def grid(m):
    for h in range(-16,10):
        for j in range(32,64):
            a,b = j << max(h,0), 32 << max(-h,0)
            d = gcd(a,b)
            a,b = a//d,b//d
            yield (a,b), tuple((-a)**i*b**(m-i) for i in range(m+1))
grids = {m:list(grid(m)) for m in range(2,7)}

def separators(rows,m):
    if any(s[0]<=0 or s[-1]<=0 for s in rows):
        return None
    samples = []
    # Test the endpoints first so failed separator guesses are cheap.
    order = [rows[0],rows[-1]]+rows[1:-1]
    want = -1
    for frac,w in grids[m]:
        if all(want*sum(a*b for a,b in zip(s,w))>0 for s in order):
            samples.append(frac)
            if len(samples) == m-1:
                return samples
            want = -want
    return None

def certify(rows,m,depth=0,index=0):
    witness = separators(rows,m)
    if witness is not None:
        return [(depth,index,witness)]
    if depth >= 7:
        return [(depth,index,None)]
    a,b = split(rows)
    return certify(a,m,depth+1,2*index) + certify(b,m,depth+1,2*index+1)

for r in range(5,R+1):
    proofs = {k:certify(controls(r,k),(r-1)//2) for k in range(1,r)}
    missing = [(k,h,j) for k,p in proofs.items() for h,j,w in p if w is None]
    print("rank",r,"punctures",len(proofs),
          "certified leaves by dyadic depth",dict(Counter(h for p in proofs.values() for h,j,w in p if w is not None)),
          "unresolved",missing[:10],"total unresolved",len(missing),flush=True)
    if r in (5,14):
        print("affine certificates (depth, index, positive -z separators):",proofs[r-1],flush=True)
```
