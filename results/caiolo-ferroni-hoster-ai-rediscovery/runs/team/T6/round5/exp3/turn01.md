```python
from itertools import product
from math import prod, comb
from fractions import Fraction
import numpy as np
import sympy as sp

edges = [(0,2),(2,1), (0,3),(3,4),(4,1), (0,5),(5,6),(6,1)]
shape = (3,)*8
top = (2,)*8

def rank(p):
    parent = list(range(7))
    def root(i):
        while parent[i] != i:
            i = parent[i]
        return i
    for k,(i,j) in zip(p,edges):
        if k:
            parent[root(i)] = root(j)
    vertices, links = [0]*7, [0]*7
    for i in range(7):
        vertices[root(i)] += 1
    for k,(i,j) in zip(p,edges):
        links[root(i)] += k
    return sum(map(min,vertices,links))

def matching_rank(p):
    links = [e for k,e in zip(p,edges) for _ in range(k)]
    owner = [-1]*7
    def augment(j,seen):
        for v in links[j]:
            if v not in seen:
                seen.add(v)
                if owner[v] < 0 or augment(owner[v],seen):
                    owner[v] = j
                    return True
        return False
    return sum(augment(j,set()) for j in range(len(links)))

ranks = np.empty(shape,dtype=np.int8)
for p in np.ndindex(shape):
    ranks[p] = rank(p)
    assert ranks[p] == matching_rank(p)
flat = np.ones(shape,dtype=bool)
for i in range(8):
    a = ranks.swapaxes(0,i)
    flat.swapaxes(0,i)[:2] &= a[1:] > a[:2]
assert ranks[top] == 7 and flat[top]
print("Flat patterns by rank:", np.bincount(ranks[flat]).tolist())

def zeta(arr,m):
    z = arr.copy()
    for i,k in enumerate(m):
        a = z.swapaxes(0,i)
        a[2] += a[0] + k*a[1]
        a[1] += a[0]
    return z

def gamma(m):
    # C[mask][Q]: flags of these interior ranks contained in fixed labeled Q.
    # For n<=19, even the maximal flag count is bounded by 19**7.
    C = [np.ones(shape,dtype=np.int64)]
    f = [1]
    for mask in range(1,64):
        r = mask.bit_length()
        prev = mask ^ (1 << (r-1))
        C.append(zeta(np.where(flat & (ranks == r), C[prev], 0),m))
        f.append(int(C[-1][top]))
    h = f.copy()
    for bit in (1,2,4,8,16,32):
        for mask in range(64):
            if mask & bit:
                h[mask] -= h[mask ^ bit]
    assert min(h) >= 0
    g = [0]*4
    for S in range(32):
        if not (S & (S << 1)):
            g[S.bit_count()] += h[63 ^ S]
    # Independent constant coefficient from the spanning-subset expansion of chi.
    mu = sum(prod((1,-k,k-1)[j] for k,j in zip(m,p))
             for p in np.ndindex(shape) if ranks[p] == 7)
    assert g[0] == -mu
    return g

corners = []
for mask in range(8):
    u,v,w = (2+((mask >> i)&1) for i in range(3))
    corners.append(gamma((u,2,2,v,2,2,2,w)))
B = [row.copy() for row in corners]
for bit in (1,2,4):
    for mask in range(8):
        if mask & bit:
            B[mask] = [x-y for x,y in zip(B[mask],B[mask^bit])]
print("Shifted Gamma rows in order 1,U,V,UV,W,UW,VW,UVW:", B)

U,V,W = sp.symbols("U V W")
a,b,c,d = [sp.Poly.from_dict(
    {tuple((k>>i)&1 for i in range(3)): B[k][j] for k in range(8)},
    (U,V,W),domain=sp.ZZ) for j in range(4)]
D = b*b*c*c - 4*a*c**3 - 4*d*b**3 - 27*a*a*d*d + 18*a*b*c*d
co = [int(D.nth(i,j,k)) for i,j,k in product(range(5),repeat=3)]
print("Discriminant: degrees, constant, #positive/zero/negative, min/max coefficient:",
      D.degree_list(), co[0], (sum(x>0 for x in co),co.count(0),sum(x<0 for x in co)),
      min(co),max(co))

grid_min = grid_max = first_bad = None
negative = zero = 0
for u,v in product(range(63),repeat=2):
    def pair(k):
        return [B[k][j]+u*B[k+1][j]+v*B[k+2][j]+u*v*B[k+3][j] for j in range(4)]
    p,q = pair(0),pair(4)
    for w in range(63):
        a0,b0,c0,d0 = g = [y+w*z for y,z in zip(p,q)]
        disc = b0*b0*c0*c0-4*a0*c0**3-4*d0*b0**3-27*a0*a0*d0*d0+18*a0*b0*c0*d0
        key = (disc,(u+2,v+2,w+2))
        if grid_min is None or disc < grid_min[0]: grid_min = key
        if grid_max is None or disc > grid_max[0]: grid_max = key
        negative += disc < 0
        zero += disc == 0
        if disc < 0 and first_bad is None:
            H = [sum(g[j]*comb(6-2*j,i-j) for j in range(4) if j<=i<=6-j)
                 for i in range(7)]
            first_bad = (key,g,H)
print("Grid count, negative, zero, min, max, first failure:",
      63**3,negative,zero,grid_min,grid_max,first_bad)

def cleared(g,s):
    p,q = s.numerator,s.denominator
    return sum(g[j]*(-p)**j*q**(3-j) for j in range(4))
simple = sorted({Fraction(p,q) for p,q in product(range(1,25),repeat=2)},
                key=lambda s:(s.numerator+s.denominator,s))
for s in simple:
    m1 = min(-cleared(g,s) for g in B)
    if m1 <= 0: continue
    for t in simple:
        m2 = min(cleared(g,t) for g in B)
        if t>s and m2>0:
            print("Common separator magnitudes and signed coefficient minima:",
                  str(s),str(t),(min(g[0] for g in B),m1,m2,min(g[3] for g in B)))
            break
    else: continue
    break
```
