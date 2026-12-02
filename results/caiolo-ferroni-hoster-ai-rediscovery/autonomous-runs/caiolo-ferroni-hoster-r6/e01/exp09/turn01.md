```python
from itertools import product
from math import comb
from fractions import Fraction
import numpy as np

class Flags:
    def __init__(self, r):
        self.r = r
        self.full = (1 << (r-1)) - 1
        self.ranks = [tuple(i+1 for i in range(r-1) if mask >> i & 1)
                      for mask in range(self.full+1)]
        gaps = [tuple(v-u for u,v in zip((0,)+T, T)) for T in self.ranks]
        idx = {d:i for i,d in enumerate(gaps)}
        self.splits = []
        for d in gaps:
            pairs = []
            for v in product(*(range(k+1) for k in d)):
                w = tuple(k-i for k,i in zip(d,v))
                pairs.append((idx[tuple(filter(None,v))], idx[tuple(filter(None,w))]))
            self.splits.append(pairs)
        self.stable = [s for s in range(1 << (r-2)) if not (s & (s << 1))]

    def line(self,a):
        return [0 if T and T[-1]>2 else a if 1 in T else 1 for T in self.ranks]

    def plane(self,q):
        N = q*q+q+1
        return [0 if T and T[-1]>3 else
                N*(q+1) if 1 in T and 2 in T else
                N if 1 in T or 2 in T else 1 for T in self.ranks]

    def mul(self,A,B):
        return [sum(A[i]*B[j] for i,j in pairs) for pairs in self.splits]

    def gamma(self,flags):
        h = flags.copy()
        for bit in range(self.r-1):
            k = 1 << bit
            for i in range(self.full+1):
                if i & k:
                    h[i] -= h[i^k]
        g = [0]*((self.r-1)//2+1)
        for s in self.stable:
            g[s.bit_count()] += h[self.full^s]
        return g

def newton(grid,naxes):
    # Coefficients in the product of binomial(parameter - baseline, index).
    out = grid.copy()
    for axis in range(naxes):
        v = out.swapaxes(0,axis)
        for i in range(1,len(v)):
            v[i:] = v[i:] - v[i-1:-1]
    return out

def analyze(label,G):
    z = G.ndim-1
    if G.shape[-1] == 3:
        d,c,b = (G[...,i] for i in range(3))
        D = c*c - 4*b*d
    else:
        d,c,b,a = (G[...,i] for i in range(4))
        D = b*b*c*c - 4*a*c**3 - 4*b**3*d - 27*a*a*d*d + 18*a*b*c*d
    print(label, "baseline gamma", list(G[(0,)*z]), "baseline disc", D[(0,)*z])
    bad = np.argwhere(D < 0)
    if len(bad):
        ix = tuple(map(int,bad[0]))
        print("NEGATIVE at parameter offsets", ix, "gamma", list(G[ix]), "disc", D[ix])
    C = newton(D,z)
    neg = np.argwhere(C<0)
    pos = C[C>0]
    print("discriminant Newton certificate: shape", C.shape, "nonzero",
          np.count_nonzero(C), "negative",len(neg), "least positive", min(pos),
          "sum",sum(C.flat), "first negative indices",neg[:5].tolist())
    assert sum(C.flat[i] for i in []) == 0
    assert sum(C[ix]*np.prod([comb(n-1,k) for n,k in zip(C.shape,ix)],dtype=object)
               for ix in np.ndindex(C.shape)) == D[(-1,)*z]

    coeff = newton(G,z)
    basis = set(tuple(row) for row in coeff.reshape(-1,G.shape[-1]) if any(row))
    base = tuple(G[(0,)*z])
    print("gamma Newton vectors",len(basis),"minimum component", min(min(g) for g in basis))
    tests = sorted({Fraction(i,j) for i in range(1,65) for j in range(1,65)},
                   key=lambda s:(max(s.numerator,s.denominator),s.denominator,s.numerator))
    def sign_at(s):
        u,v = s.numerator,s.denominator
        weights = [(-u)**i*v**(len(base)-1-i) for i in range(len(base))]
        def val(g):
            return sum(c*w for c,w in zip(g,weights))
        y = val(base)
        if not y:
            return 0
        sign = 1 if y>0 else -1
        return sign if all(sign*val(g)>=0 for g in basis) else 0
    signs = {s:sign_at(s) for s in tests}
    if len(base)==3:
        print("common negative evaluation at t=-s, s =",
              next((str(s) for s in tests if signs[s]==-1),None))
    else:
        print("common alternating evaluations at t=-s1,-s2:",
              next(((str(s),str(v)) for s in tests if signs[s]==-1
                    for v in tests if v>s and signs[v]==1),None))
    print(flush=True)

# A line parameter occurs at most once in a local flag; q has degree at most 3
# in one plane flag. The cubic discriminant is homogeneous of degree four.
F = Flags(7)
G = np.empty((13,5,5,4),dtype=object)
for i,j,k in np.ndindex(G.shape[:-1]):
    q,a,b = 2+i,3+j,3+k
    g = F.gamma(F.mul(F.plane(q), F.mul(F.line(a), F.line(b))))
    assert g[0] == q**3*(a-1)*(b-1)
    G[i,j,k] = g
analyze("rank 7, axes (q-2,a-3,b-3)",G)

# Rank-six proper flags see at most five active factors. Each unit of
# rank costs at most degree 2 in q and at most degree 1 in a.
# Thus the quadratic discriminant has coordinate degrees <=(10,10,10,20).
F = Flags(6)
active = [(i,j) for i in range(6) for j in range(6-i)]
weights = np.array([[[comb(M,i)*comb(N,j) for i,j in active]
                     for N in range(11)] for M in range(11)],dtype=object)
G = np.empty((11,11,11,21,3),dtype=object)
for A,Q in product(range(11),range(21)):
    a,q = 3+A,2+Q
    L,P = F.line(a),F.plane(q)
    base = F.mul(F.mul(L,L),P)
    L[0] = P[0] = 0  # subtract the factor that stays at rank zero
    table = {}
    for i,j in active:
        table[i,j] = (base if i==j==0 else
                      F.mul(table[i,j-1],P) if j else F.mul(table[i-1,0],L))
    G[:,:,A,Q,:] = weights @ np.array([F.gamma(table[key]) for key in active],dtype=object)
analyze("rank 6, axes (m-2,n-1,a-3,q-2)",G)
```
