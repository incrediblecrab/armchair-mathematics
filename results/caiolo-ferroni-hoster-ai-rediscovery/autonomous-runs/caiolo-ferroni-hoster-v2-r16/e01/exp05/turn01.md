```python
from itertools import product
from functools import cache
from math import comb, factorial, gcd
from collections import Counter
import sympy as sp

p = [0 if s == 0 else 4 if s.bit_count() == 1 else
     6 if s.bit_count() == 2 and s != 12 else 8 for s in range(16)]
assert all(p[i] + p[j] >= p[i | j] + p[i & j]
           for i in range(16) for j in range(16))

@cache
def rank(v):
    return min(p[s] + sum(v[i] for i in range(4) if not (s >> i) & 1)
               for s in range(16))

# The symbol 4 denotes full. Capping a count at 4 preserves rank:
# adjoining its block to the minimizing set costs at most p({i})=4.
V = sorted((v for v in product(range(5), repeat=4)
            if all(rank(v[:i] + (v[i]+1,) + v[i+1:]) > rank(v)
                   for i in range(4) if v[i] < 4)), key=rank)
idx = {v: i for i, v in enumerate(V)}
r = list(map(rank, V))
edges = []
for j, v in enumerate(V):
    row = []
    for u in product(*(range(k+1) for k in v)):
        if u == v or u not in idx:
            continue
        i = idx[u]
        weight = 1
        factors = []
        for b in range(4):
            if v[b] < 4:
                weight *= comb(v[b], u[b])
            elif 0 < u[b] < 4:
                factors.append((b//2, u[b]))
        row.append((i, r[j]-r[i], weight, tuple(factors)))
    edges.append(row)
print("flat profiles by rank:", sorted(Counter(r).items()), flush=True)

@cache
def direct(m, n):
    choose = {(b,k): comb(N,k) for b,N in enumerate((m,n)) for k in range(4)}
    # A_uv=(-x)^d Z_uv, B_uv=(-1)^d Z_uv, K=A^{-1}B.
    # H*=C^{-1}A with C=(xA-B)/(x-1), C_uv=(-1)^d[1+...+x^d]Z_uv.
    F = [[1]]
    for j in range(1,len(V)):
        q = r[j]
        groups = [[0]*(q-d+1) for d in range(q+1)]
        for i,d,w,factors in edges[j]:
            for f in factors:
                w *= choose[f]
            w *= (-1)**d
            g = groups[d]
            for k,val in enumerate(F[i]):
                g[k] += w*val
        fj = [0]*(q+1)
        for d in range(1,q+1):
            for k,val in enumerate(groups[d]):
                for h in range(k,k+d+1):
                    fj[h] -= val
        F.append(fj)
    H = F[-1][:]
    for d in range(1,9):
        for k,val in enumerate(groups[d]):
            H[k+d] += val
    assert H.pop() == 0 and H == H[::-1]
    gam = []
    for k in range(4):
        gam.append(H[k] - sum(gam[i]*comb(7-2*i,k-i) for i in range(k)))
    assert all(v > 0 for v in gam)
    return tuple(gam)

def disc(g):
    a,b,c,d = g
    return b*b*c*c - 4*a*c**3 - 4*b**3*d - 27*a*a*d*d + 18*a*b*c*d

for m,n in [(16,4),(4,4),(4,16)]:
    g = direct(m,n)
    print("sample (m,n), gamma, discriminant:", (m,n), g, disc(g), flush=True)

grid = {(i,j): direct(i+4,j+4) for i,j in product(range(7),repeat=2)}
U,W = sp.symbols("U W")
# Ordinary monomial coordinates U=m-4, W=n-4, scaled by (6!)^2.
def basis(k):
    f = sp.Poly(factorial(6)//factorial(k), U)
    for i in range(k):
        f *= sp.Poly(U-i,U)
    return [int(f.nth(i)) for i in range(k+1)]
bs = [basis(k) for k in range(7)]
coeff = [Counter() for _ in range(4)]
for i,j in product(range(7),repeat=2):
    weights = [(a,b,(-1)**(i+j-a-b)*comb(i,a)*comb(j,b))
               for a,b in product(range(i+1),range(j+1))]
    diffs = [sum(w*grid[a,b][k] for a,b,w in weights) for k in range(4)]
    for h,v in enumerate(bs[i]):
        for l,w in enumerate(bs[j]):
            for k in range(4):
                coeff[k][h,l] += diffs[k]*v*w
scale = factorial(6)**2
div = gcd(scale, *(v for c in coeff for v in c.values()))
scale //= div
G = [sp.Poly.from_dict({ij:v//div for ij,v in c.items() if v},(U,W),domain=sp.ZZ)
     for c in coeff]

def at(m,n):
    return tuple(int(f.eval({U:m-4,W:n-4}))//scale for f in G)
for n in range(4,23):
    g = direct(n*n,n)
    assert all(f.eval({U:n*n-4,W:n-4}) == scale*v for f,v in zip(G,g))
for m,n in [(4,37),(31,5),(12,19)]:
    assert at(m,n) == direct(m,n)
print("common gamma scale:",scale,"gamma bidegrees:",[f.degree_list() for f in G])
def stats(f):
    a = f.coeffs()
    return (len(a),sum(v < 0 for v in map(int,a)),min(a),f.TC())
print("shifted gamma (terms, negatives, minimum nonzero coefficient, constant):",
      [stats(f) for f in G])
D = disc(G)
print("shifted scaled discriminant bidegree, coefficient stats:",D.degree_list(),stats(D))
s = sp.symbols("s")
S = sp.Poly(s,s)
def diag(f):
    X = (S+4)**2-4
    return sum((c*X**i*S**j for (i,j),c in f.terms()),sp.Poly(0,s))
dg = [diag(f) for f in G]
dd = disc(dg)
print("m=n^2, s=n-4: gamma degrees, diagonal discriminant degree and stats:",
      [f.degree() for f in dg],dd.degree(),stats(dd))
lead = [int(f.nth(max(h.degree() for h in dg))) for f in dg]
print("diagonal leading gamma vector, primitive:", [v//gcd(*lead) for v in lead])

# Seek two fixed rational separators for the reciprocal cubic on the entire quadrant.
A,B,C,E = G
signs = {}
for k in range(1,513):
    # Evaluate 8^3 P(-k/8); coefficientwise signs certify its sign everywhere.
    Q = -k**3*A + 8*k*k*B - 64*k*C + 512*E
    cc = Q.coeffs()
    if Q.TC() > 0 and min(cc) >= 0:
        signs[k] = 1
    elif Q.TC() < 0 and max(cc) <= 0:
        signs[k] = -1
neg = [k for k in signs if signs[k] == -1]
pos = [k for k in signs if signs[k] == 1 and any(j<k for j in neg)]
if pos:
    k = next((i for i in pos if i%8 == 0),pos[0])
    l = next((i for i in neg if i<k and i%8 == 0),min(neg))
    for j in (k,l):
        q = -j**3*A + 8*j*j*B - 64*j*C + 512*E
        print("separator t, stats of sign-corrected 512*scale*P(t):",
              sp.Rational(-j,8),stats(signs[j]*q))
if stats(D)[1]:
    hits = [(m,n) for m,n in product([4,5,6,8,12,20,50,100,1000,10**5],repeat=2)
            if disc(at(m,n)) < 0]
    for m,n in hits[:1]:
        g = direct(m,n)
        print("directly verified candidate:",m,n,g,disc(g))
```
