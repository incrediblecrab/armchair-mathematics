```python
from itertools import combinations
from functools import cache
from math import isqrt
from collections import Counter
import numpy as np
from scipy.sparse import csr_matrix
import sympy as sp

prefix = [(1,6),(0,1),(2,3),(4,5),(2,4),(1,2)]
edges = prefix + [e for e in combinations(range(7),2)
                  if e != (0,6) and e not in prefix]
extra = [s for s in combinations(range(6),4) if (4 in s) != (5 in s)]
assert (len(edges), len(extra)) == (20,8)
supports = edges + extra
raw = [sum(1 << i for i in s) for s in supports]
# Dropping coordinate 6 is injective on the even-weight subspace.
v = [x & 63 for x in raw]
ground = [(1 << 20)-1 | (m << 20) for m in range(256)]
print("Optional columns, least significant subset bit first:", extra, flush=True)

# Every flat in a deletion has a unique span generated in the largest matroid.
spaces = [{frozenset([0])}]
for r in range(6):
    spaces.append({U.union(y ^ x for y in U)
                   for U in spaces[-1] for x in v if x not in U})
levels = [sorted(sum(1 << i for i,x in enumerate(v) if x in U) for U in layer)
          for layer in spaces]
assert all(len(L) == len(set(L)) for L in levels) and len(levels[6]) == 1

@cache
def rank(mask):
    basis = [0]*6
    while mask:
        bit = mask & -mask
        mask ^= bit
        x = v[bit.bit_length()-1]
        while x:
            j = x.bit_length()-1
            if not basis[j]:
                basis[j] = x
                break
            x ^= basis[j]
    return sum(bool(x) for x in basis)

active = [np.array([[rank(F & E) == r for E in ground] for F in L],
                   dtype=np.int64) for r,L in enumerate(levels)]
print("Largest lattice rank sizes:", list(map(len,levels)), flush=True)

# Independent full calculation: flag f by rank-selected strict chains,
# Boolean inversion to flag h, then Theorem 4.9. No edge labels here.
lv = [np.array(L,dtype=np.int64) for L in levels]
inc = {(i,j): csr_matrix((lv[j][:,None] & lv[i]) == lv[i], dtype=np.int64)
       for j in range(2,6) for i in range(1,j)}
dp = {}
f = np.ones((32,256),dtype=np.int64)
for T in range(1,32):
    j = T.bit_length()
    P = T ^ (1 << (j-1))
    dp[T] = active[j] if P == 0 else active[j] * (inc[P.bit_length(),j] @ dp[P])
    f[T] = dp[T].sum(axis=0)
beta = f.copy()
for i in range(5):
    for T in range(32):
        if T & (1 << i):
            beta[T] -= beta[T ^ (1 << i)]
assert beta.min() >= 0
gamma = np.zeros((3,256),dtype=np.int64)
for S in range(16):
    if not (S & (S << 1)):
        gamma[S.bit_count()] += beta[31 ^ S]
G = [tuple(map(int,row)) for row in gamma.T]

# Order-sensitive calculation: enumerate saturated chains through H.
# Retain isolated ascents at positions 1..4 and require a final descent.
dense = sum(1 << i for i,x in enumerate(raw) if not (x & 64))
fixed = sum(1 << i for i,x in enumerate(raw) if (x & 48).bit_count()%2 == 0)

def hyperplane_terms(H):
    assert H in levels[5]
    below = [[(i,F) for i,F in enumerate(L) if F & H == F] for L in levels[:6]]
    atlas = {L: [(U,U ^ L,active[r+1][j]) for j,U in below[r+1] if U & L == L]
             for r in range(5) for _,L in below[r]}
    result = []
    for m,E in enumerate(ground):
        lastbit = (E & ~H) & -(E & ~H)
        adj = {L: [(U,(E & d) & -(E & d)) for U,d,valid in covers if valid[m]]
               for L,covers in atlas.items()}
        count = [0,0,0]
        def walk(L,prev,up,k):
            if L == H:
                if prev > lastbit:
                    count[k] += 1
                return
            for U,b in adj[L]:
                asc = prev != 0 and prev < b
                if not (up and asc):
                    walk(U,b,asc,k+asc)
        walk(0,0,False,0)
        result.append(tuple(count))
    return result

S = hyperplane_terms(dense)
P = hyperplane_terms(fixed)
assert G[0] == (600,9964,12832)
assert S[0] == (120,1114,867)
assert set(P) == {(0,1,8)}

def disc(p):
    a,b,c = p
    return b*b-4*a*c

def at(p,n,d):
    a,b,c = p
    return d*d*a-n*d*b+n*n*c

def hstar(p):
    a,b,c = p
    u,w = 5*a+b,10*a+3*b+c
    return (a,u,w,w,u,a)

assert all(min(p)>0 and disc(p)>0 for p in S)
# Exact dyadic bins for the two endpoints (b +/- sqrt(D))/(2c).
# Check symbolically that no bin comparison conflates distinct endpoints.
def rootbin(p,sign):
    a,b,c = p
    D = disc(p) << 160
    s = isqrt(D)
    return ((b << 80) + (s if sign == 1 else -(s + (s*s != D)))) // (2*c)

def root(p,sign):
    a,b,c = p
    return (b+sign*sp.sqrt(disc(p)))/(2*c)

for sign in [-1,1]:
    seen = {}
    for p in set(S):
        k = rootbin(p,sign)
        if k in seen:
            assert sp.simplify(root(p,sign)-root(seen[k],sign)) == 0
        seen[k] = p

lo = [rootbin(p,-1) for p in S]
hi = [rootbin(p,1) for p in S]
# Compare the lower root to 1/8 by the vertex and the polynomial value.
def compare_cut(p):
    a,b,c = p
    if 8*b <= 2*c:
        return -1
    val = at(p,1,8)
    return (val > 0) - (val < 0)

cut = [compare_cut(p) for p in S]
g9 = [at(p,1,9) for p in G]
gd = [disc(p) for p in G]
print("Distinct dense/full triples:",len(set(S)),len(set(G)))
print("Dense lower endpoint vs 1/8 (-1,0,1):",sorted(Counter(cut).items()))
print("Full 81G(-1/9) range:",min(g9),max(g9),
      "nonnegative:",sum(x>=0 for x in g9))
print("Full discriminant range:",min(gd),max(gd),
      "nonpositive:",sum(x<=0 for x in gd))
print("k | cases | lower >= 1/8 | dense 625S(-3/25)>=0 | "
      "masks attaining min/max lower (first) | range of 81G(-1/9)")
for k in range(9):
    I = [m for m in range(256) if m.bit_count()==k]
    print(k,len(I),sum(cut[m]>=0 for m in I),sum(at(S[m],3,25)>=0 for m in I),
          min(I,key=lo.__getitem__),max(I,key=lo.__getitem__),
          (min(g9[m] for m in I),max(g9[m] for m in I)))
diff = [lo[m | 1<<i]-lo[m] for m in range(256) for i in range(8) if not m>>i&1]
print("Single-column changes in lower endpoint (down,equal,up):",
      [sum((x>0)-(x<0)==sgn for x in diff) for sgn in [-1,0,1]])
witness = {0,255,lo.index(min(lo)),lo.index(max(lo)),hi.index(min(hi)),
           hi.index(max(hi)),gd.index(min(gd)),g9.index(max(g9))}
badlocal = [m for m in range(256) if cut[m]>=0]
if badlocal:
    witness.add(min(badlocal,key=lambda m:(m.bit_count(),m)))
print("Witness rows: mask, dense triple, exact dense interval in q, "
      "64S(-1/8), full triple, 81G(-1/9), full discriminant")
for m in sorted(witness):
    print(m,S[m],(root(S[m],-1),root(S[m],1)),at(S[m],1,8),G[m],g9[m],gd[m])
for m,p in enumerate(G):
    if disc(p)<0 or min(p)<=0:
        print("Full candidate:",m,[extra[i] for i in range(8) if m>>i&1],
              p,hstar(p),disc(p))
```
