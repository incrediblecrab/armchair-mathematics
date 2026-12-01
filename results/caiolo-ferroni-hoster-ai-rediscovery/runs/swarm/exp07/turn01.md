```python
from itertools import product
from math import comb
import numpy as np
import sympy as sp

class Transfer:
    def __init__(self, edges, caps):
        self.caps = tuple(caps)
        self.shape = tuple(c + 1 for c in caps)
        rank = np.empty(self.shape, dtype=np.int8)
        for state in np.ndindex(self.shape):
            parent = list(range(7))
            def root(v):
                while parent[v] != v:
                    v = parent[v]
                return v
            for (u,v), n in zip(edges, state):
                if n:
                    parent[root(u)] = root(v)
            vertices, counts = [0]*7, [0]*7
            for v in range(7):
                vertices[root(v)] += 1
            for (u,v), n in zip(edges, state):
                counts[root(u)] += n
            rank[state] = sum(map(min, vertices, counts))
        flat = np.ones(self.shape, dtype=bool)
        for i in range(len(caps)):
            a, b = flat.swapaxes(0,i), rank.swapaxes(0,i)
            a[:-1] &= b[:-1] < b[1:]
        self.rank, self.flat = rank, flat
        assert rank[self.caps] == 7

    def gamma(self, sizes):
        # zeta transform: count lower flats inside one fixed upper flat
        def zeta(a):
            for i,c in enumerate(self.caps):
                v = a.swapaxes(0,i)
                if c == 2:
                    v[2] += v[0] + sizes[i]*v[1]
                v[1] += v[0]
            return a
        f = np.ones(self.shape + (1,), dtype=np.int64)
        for r in range(1,7):
            layer = f * ((self.rank == r) & self.flat)[...,None]
            f = np.concatenate((f,zeta(layer)), axis=-1)
        beta = [int(a) for a in f[self.caps]]
        assert beta[0] == 1 and beta[1] == sum(sizes)
        for i in range(6):
            for mask in range(64):
                if mask & (1<<i):
                    beta[mask] -= beta[mask^(1<<i)]
        g = [0]*4
        for s in range(32):
            if not (s & (s<<1)):
                g[s.bit_count()] += beta[63^s]
        # Independent check of g0 via the spanning-subset Mobius sum.
        w = np.ones(self.shape, dtype=np.int64)
        for i,c in enumerate(self.caps):
            vals = [1,-sizes[i]] + ([sizes[i]-1] if c == 2 else [])
            w *= np.array(vals).reshape(tuple(len(vals) if j==i else 1 for j in range(len(sizes))))
        assert g[0] == -int(w[self.rank==7].sum()) and min(g)>0
        return g

def certificate(gs, variables):
    p = [sp.Poly(q,*variables) for q in gs]
    d,c,b,a = p
    D = b*b*c*c - 4*a*c**3 - 4*b**3*d - 27*a*a*d*d + 18*a*b*c*d
    print("discriminant: degrees, terms, min coefficient, constant, negative coefficients:",
          D.degree_list(),len(D.terms()),min(D.coeffs()),D.TC(),sum(1 for v in D.coeffs() if v<0))
    return D

def example(gs, subs):
    d,c,b,a = [int(sp.sympify(v).subs(subs)) for v in gs]
    h = [sum(g*comb(6-2*j,i-j) for j,g in enumerate((d,c,b,a)) if 0<=i-j<=6-2*j) for i in range(7)]
    print("example gamma, H* low-to-high, discriminant:",(d,c,b,a),h,
          b*b*c*c-4*a*c**3-4*b**3*d-27*a*a*d*d+18*a*b*c*d)

inner = [(0,i) for i in (1,3,5)]
rims = [(1,2),(3,4),(5,6)]
claw = Transfer(inner+rims,[2]*6)
u,v = sp.symbols("u v")
rows = [[claw.gamma([2,2,2+i]+[2+k]*3) for k in range(4)] for i in range(2)]
def interpolate(row,j):
    return sp.interpolate([(k,row[k][j]) for k in range(4)],v)
C = [sp.expand((1-u)*interpolate(rows[0],j) + u*interpolate(rows[1],j)) for j in range(4)]
print("CLAW: u=s-2, v=t-2. Gamma coefficient list:",C)
assert [int(p.subs({u:2,v:4})) for p in C] == claw.gamma([2,2,4,6,6,6])
certificate(C,(u,v))
example(C,{u:2,v:2})

wind = Transfer(inner+[(0,i) for i in (2,4,6)]+rims,[1]*6+[2]*3)
Wrows = [wind.gamma([1]*6 + [3]*k + [2]*(3-k)) for k in range(4)]
W = [[sum((-1)**(k-i)*comb(k,i)*Wrows[i][j] for i in range(k+1)) for k in range(4)] for j in range(4)]
print("WINDMILL: gamma rows in elementary symmetric basis of rim sizes minus 2:",W)
p,q,r = sp.symbols("p q r")
E = [1,p+q+r,p*q+q*r+r*p,p*q*r]
G = [sum(m*n for m,n in zip(row,E)) for row in W]
assert [int(g.subs({p:0,q:1,r:2})) for g in G] == wind.gamma([1]*6+[2,3,4])
certificate(G,(p,q,r))
example(G,{p:0,q:1,r:2})
```
