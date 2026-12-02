```python
from functools import cache
from itertools import product
from math import comb
from collections import Counter

# Strengthen the same test to arbitrary field orders. In a flag, the
# left subspace choices have q-degree <= 3. On the right, Gaussian
# factors count a nested flag h <= s <= j <= ... <= 3. Their p-degree
# plus binom(s-h,2) from Mobius inversion is <= 3. For h <= 2 the
# subset binomial adds at most 5; for h = 3 there are no Gaussian or
# Mobius factors and the subset binomial has p-degree <= 10.
# Thus D has multidegree <= (20,6,10) in (p,q,m).
dims = (21, 7, 11)
small = sorted(((i, k) for i in range(3) for k in range(6-i)), key=sum)
xs = (0, 1, 2)
T = [[(-1)**d * sum(x**a for a in range(d+1)) for d in range(7)] for x in xs]

@cache
def gb(n, k, z):
    if k < 0 or k > n:
        return 0
    if k == 0 or k == n:
        return 1
    return gb(n-1, k-1, z) + z**k * gb(n-1, k, z)

def invert_row(rank, row):
    return tuple(-sum(n * f[a] * T[a][rank-r] for r, n, f in row)
                 for a in range(3))

@cache
def small_F(q):
    F = {}
    for i, k in small:
        if i+k == 0:
            F[i, k] = (1, 1, 1)
        else:
            row = [(h+l, gb(i,h,q)*comb(k,l), F[h,l])
                   for h in range(i+1) for l in range(k+1) if h+l < i+k]
            F[i,k] = invert_row(i+k, row)
    return F

@cache
def right_rows(p, mult):
    span = {}
    for j in range(4):
        for k in range(6):
            span[j,k] = (comb(mult * sum(p**a for a in range(j)), k)
                         - sum(gb(j,h,p)*span[h,k] for h in range(j)))
    return [{(i,k): sum(gb(j,s,p)*span[s,k] for s in range(j+1) if i+k < 3+s)
             for i,k in small} for j in range(4)]

def gamma(p, q, mult):
    F = small_F(q)
    big = []
    for j, counts in enumerate(right_rows(p, mult)):
        row = [(i+k, gb(3,i,q)*n, F[i,k]) for (i,k),n in counts.items() if n]
        row += [(3+h, gb(j,h,p), big[h]) for h in range(j)]
        big.append(invert_row(3+j, row))
    H = [big[3][a] + sum(n*f[a]*(-x)**(6-r) for r,n,f in row)
         for a,x in enumerate(xs)]
    A = H[0]
    B, rem = divmod(H[2] - 243*A - 6*(H[1]-32*A), 6)
    assert rem == 0
    C, rem = divmod(H[1]-32*A-8*B, 2)
    assert rem == 0
    return A, B, C

def disc(g):
    A, B, C = g
    return B*B - 4*A*C

keys = list(product(*(range(n) for n in dims)))
tab = {k: disc(gamma(k[0]+2,k[1]+2,k[2]+1)) for k in keys}
print("minimum D on interpolation grid (value, shifted indices):",
      min((v,k) for k,v in tab.items()))

for axis, length in enumerate(dims):
    new = {}
    for base in keys:
        if base[axis]:
            continue
        def ix(i):
            return base[:axis]+(i,)+base[axis+1:]
        line = [tab[ix(i)] for i in range(length)]
        for i in range(length):
            new[ix(i)] = line[0]
            line = [b-a for a,b in zip(line,line[1:])]
    tab = new

for p,q,m in [(23,9,12),(31,101,17),(101,31,101)]:
    direct = disc(gamma(p,q,m))
    reconstructed = sum(v*comb(p-2,i)*comb(q-2,j)*comb(m-1,k)
                        for (i,j,k),v in tab.items())
    assert reconstructed == direct

neg = [(k,v) for k,v in tab.items() if v < 0]
pos = [(k,v) for k,v in tab.items() if v > 0]
print("Newton coefficients positive, zero, negative:", len(pos),len(tab)-len(pos)-len(neg),len(neg))
print("nonzero degrees:", tuple(max(k[a] for k,v in tab.items() if v) for a in range(3)))
print("constant and smallest positive coefficient:", tab[0,0,0],min(v for k,v in pos))
print("negative coefficient examples:", neg[:6])

# Independent corner check: enumerate flats directly from ranks on the
# 14 labeled elements, with no compressed flat types or Gaussian counts.
rF = []
for mask in range(128):
    span = {0}
    for v in range(1,8):
        if mask & (1 << (v-1)):
            span |= {w ^ v for w in span}
    rF.append(len(span).bit_length()-1)
full = (1 << 14)-1
ranks = [min(rF[s & 127]+(s >> 7).bit_count(), 3+rF[s >> 7]) for s in range(full+1)]
layers = [[] for _ in range(7)]
for s,r in enumerate(ranks):
    if all(ranks[s | (1 << a)] > r for a in range(14) if not (s >> a) & 1):
        layers[r].append(s)
covers = {u: [(v, (v^u) & -(v^u)) for v in layers[r+1] if u & v == u]
          for r in range(6) for u in layers[r]}
hh = Counter()
def descents(u, previous, mask):
    if u == full:
        hh[mask] += 1
        return
    for v,label in covers[u]:
        bit = 1 << (ranks[u]-1) if previous > label else 0
        descents(v,label,mask | bit)
descents(0,0,0)
terms = [hh[31^skip] for skip in (0,1,2,4,8,5,9,10)]
g = (terms[0],sum(terms[1:5]),sum(terms[5:]))
assert g == gamma(2,2,1)
print("Fano corner: flats by rank, maximal chains, flag terms, gamma, D:",
      [len(layer) for layer in layers],sum(hh.values()),terms,g,disc(g))
```
