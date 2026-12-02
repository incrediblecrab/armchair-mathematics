```python
from itertools import product
from functools import cache
from math import comb, prod
import numpy as np
import sympy as sp

class FourBlocks:
    def __init__(self, r):
        self.r = r
        s = self.s = r - 4
        masks = range(16)
        f = [0 if not J else s if J.bit_count() == 1 else
             (2*s if J == 12 else r-2) if J.bit_count() == 2 else r
             for J in masks]
        assert all(f[I] + f[J] >= f[I & J] + f[I | J]
                   and f[I] <= f[I | J] for I in masks for J in masks)
        outside = [[i for i in range(4) if not J >> i & 1] for J in masks]

        @cache
        def rank(u):
            return min(f[J] + sum(u[i] for i in outside[J]) for J in masks)

        # A whole block can be represented by s for rank purposes, since
        # adding that block to J costs at most f(singleton) = s.
        flats = sorted((rank(u), u) for u in product(range(s+1), repeat=4)
                       if all(u[i] == s or
                              rank(u[:i] + (u[i]+1,) + u[i+1:]) > rank(u)
                              for i in range(4)))
        self.ranks = [k for k,u in flats]
        self.keys = list(product(range(s), repeat=4))
        keyidx = {key:i for i,key in enumerate(self.keys)}
        self.rows = []
        for vpos,(k,v) in enumerate(flats):
            row = []
            for j,(l,u) in enumerate(flats[:vpos]):
                if not all(a <= b for a,b in zip(u,v)):
                    continue
                d = k-l
                assert d > 0
                key = tuple(a if b == s and a < s else 0 for a,b in zip(u,v))
                c = prod(comb(b,a) for a,b in zip(u,v) if b < s)
                # Propositions 4.6 and 4.7: use 1+...+x^d for F*,
                # but 1+...+x^(d-1) to obtain H* in the top row.
                L = min(3, d - (k == r))
                row.append((j, L, keyidx[key], c if d % 2 else -c))
            self.rows.append(row)
        assert flats[0] == (0,(0,)*4) and flats[-1] == (r,(s,)*4)

    def weights(self, n):
        b = [[comb(ni,k) for k in range(self.s)] for ni in n]
        return [b[0][i]*b[1][j]*b[2][k]*b[3][l] for i,j,k,l in self.keys]

    def gamma(self, n):
        W = self.weights(n)
        F = []
        for i,row in enumerate(self.rows):
            a,b,c,d = int(i == 0),0,0,0
            for j,L,key,m in row:
                w = m*W[key]
                A,B,C,D = F[j][L]
                a += w*A
                b += w*B
                c += w*C
                d += w*D
            F.append(((a,b,c,d), (a,a+b,b+c,c+d),
                      (a,a+b,a+b+c,b+c+d), (a,a+b,a+b+c,a+b+c+d)))
        g = []
        for k,h in enumerate((a,b,c,d)):
            g.append(h-sum(g[j]*comb(self.r-1-2*j,k-j) for j in range(k)))
        return tuple(g)

    def gamma_flags(self, n):
        W = self.weights(n)
        alpha = []
        for i,row in enumerate(self.rows):
            a = [1] + [0]*((1 << max(0,self.ranks[i]-1))-1)
            for j,L,key,m in row:
                if j:
                    bit = 1 << (self.ranks[j]-1)
                    w = abs(m)*W[key]
                    for mask,count in enumerate(alpha[j]):
                        a[bit | mask] += w*count
            alpha.append(a)
        beta = alpha[-1][:]
        for j in range(self.r-1):
            for mask in range(len(beta)):
                if mask >> j & 1:
                    beta[mask] -= beta[mask ^ (1 << j)]
        g = [0]*4
        for S in range(1 << (self.r-2)):
            if not (S & (S << 1)):
                g[S.bit_count()] += beta[(len(beta)-1) ^ S]
        return tuple(g)

def disc(g):
    a,b,c,d = g  # ascending powers
    return b*b*c*c - 4*a*c**3 - 4*b**3*d - 27*a*a*d*d + 18*a*b*c*d

def differences(A, axes):
    A = A.copy()
    for ax in axes:
        B = np.moveaxis(A, ax, 0)
        for k in range(1,len(B)):
            B[k:] = B[k:] - B[k-1:-1]
    return A

def binom_z(n,k):
    return comb(n,k) if n >= 0 else (-1)**k*comb(k-1-n,k)

def extend_axis(A, ax, values):
    T = np.array([[binom_z(n,k) for k in range(A.shape[ax])]
                  for n in values], dtype=object)
    return np.moveaxis(np.tensordot(T,A,axes=(1,ax)),0,ax)

def evaluate(C,n):
    for ni in n:
        C = np.tensordot(np.array([binom_z(ni-4,k) for k in range(len(C))],
                                  dtype=object), C, axes=1)
    return tuple(C)

for r in (8,7):
    M = FourBlocks(r)
    s = M.s
    print("rank",r,"flat profiles by rank",
          [M.ranks.count(k) for k in range(r+1)],flush=True)
    grid = np.empty((s,)*4+(4,),dtype=object)
    for idx in product(range(s),repeat=4):
        grid[idx] = M.gamma(tuple(4+i for i in idx))
    C = differences(grid,range(4))
    # Each flag has at most one whole-to-partial transition per block,
    # so these Newton coefficients determine each gamma coefficient globally.
    samples = [(4,)*4, (4,4,16,16), (5,9,24,71)]
    for n in samples:
        g = evaluate(C,n)
        assert g == M.gamma(n) == M.gamma_flags(n)
        print("sample",n,"gamma",g,"disc",disc(g),flush=True)

    # A translated Newton certificate for the discriminant over the entire
    # integer orthant, not just the equal-pair slice. Degree <=4*(s-1) per axis.
    bound = 4*(s-1)
    V = C
    for ax in range(4):
        V = extend_axis(V,ax,range(s-4,s-4+bound+1))
    D = disc(tuple(V[...,i] for i in range(4)))
    N = differences(D,range(4))
    print("disc Newton basis origin",s,"shape",N.shape,
          "negative",int(np.sum(N<0)),"zero",int(np.sum(N==0)),
          "positive",int(np.sum(N>0)),"constant",N[(0,)*4],
          "min positive",min(v for v in N.flat if v>0),flush=True)
    bad = np.argwhere(D<0)
    if len(bad):
        n = tuple(s+int(i) for i in bad[0])
        g = M.gamma_flags(n)
        print("COUNTEREXAMPLE",r,n,g,disc(g),flush=True)
        break

    if r == 8:
        h = sp.symbols("h")
        ray = [M.gamma((m,m,m*m,m*m)) for m in range(4,23)]
        assert all(g == evaluate(C,(m,m,m*m,m*m)) for m,g in enumerate(ray,4))
        T = differences(np.array(ray,dtype=object),[0])
        basis = [sp.Poly(1,h,domain=sp.QQ)]
        for k in range(1,19):
            basis.append((basis[-1]*sp.Poly(h-k+1,h)).mul_ground(sp.Rational(1,k)))
        P = [sum((int(T[k,j])*basis[k] for k in range(19)),sp.Poly(0,h,domain=sp.QQ))
             for j in range(4)]
        assert tuple(p.eval(19) for p in P) == M.gamma((23,23,529,529))
        Q = disc(P)
        signs = [sp.sign(v) for v in Q.all_coeffs() if v]
        changes = sum(a!=b for a,b in zip(signs,signs[1:]))
        print("m=4+h ray: gamma degrees",[p.degree() for p in P],
              "disc degree",Q.degree(),"disc at h=0",Q.eval(0),
              "Descartes variations",changes,"leading coefficient",Q.LC(),flush=True)
        if changes:
            print("disc root isolation h>=0",Q.intervals(inf=0),flush=True)
```

