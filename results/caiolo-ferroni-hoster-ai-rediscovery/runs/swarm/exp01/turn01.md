```python
from math import comb
from fractions import Fraction
from itertools import product
from functools import lru_cache

# Proper flat types (rank, size, contains p), followed by the top.
types = [(0,0,0), (1,1,0), (1,1,1), (2,2,0), (2,2,1),
         (3,3,0), (3,3,1), (3,4,0), (3,4,1), (4,None,1)]
top = 9

def caps(q):
    return (q-1)*(q-2)//6, (q-1)*(q-2)*(q-4)//24

@lru_cache(None)
def down(q,u,v):
    counts = [1,q-1,1,comb(q-1,2),q-1,comb(q-1,3)-u-4*v,
              comb(q-1,2)-3*u,v,u,1]
    result = []
    for i,(r,n,b) in enumerate(types):
        row = []
        for j,(s,m,c) in enumerate(types):
            if i == top:
                w = counts[j]
            elif i == j:
                w = 1
            elif s < r and c <= b and 0 <= m-c <= n-b:
                w = comb(n-b,m-c)
            else:
                w = 0
            if w:
                row.append((j,w))
        result.append(row)
    return result

def flags(q,u,v,Q,U,V,delete):
    da,db = down(q,u,v),down(Q,U,V)
    states = []
    for i,(r,n,b) in enumerate(types):
        for j,(s,m,c) in enumerate(types):
            if b != c:
                continue
            # A p-containing flat survives deletion iff at least one
            # component spans p after it is erased.
            if delete and b and not (i == 8 or j == 8 or
                                     (i == top and q > 4) or
                                     (j == top and Q > 4)):
                continue
            states.append((r+s-b,i,j))
    table = {}
    for h,i,j in sorted(states):
        if not h:
            continue
        f = [1] + [0]*((1 << (h-1))-1)
        for k,wa in da[i]:
            for l,wb in db[j]:
                entry = table.get((k,l))
                if entry is None:
                    continue
                prev, offset = entry
                w = wa*wb
                for m,val in enumerate(prev):
                    f[offset+m] += w*val
        table[i,j] = f, len(f)
    return table[top,top][0]

def gamma(f):
    b = f[:]
    for j in range(6):
        bit = 1 << j
        for m in range(64):
            if m & bit:
                b[m] -= b[m^bit]
    assert min(b) >= 0
    return tuple(sum(b[63^s] for s in range(32)
                     if not (s & (s<<1)) and s.bit_count() == k)
                 for k in range(4))

def disc(g):
    d,c,b,a = g
    return b*b*c*c - 4*a*c**3 - 4*b**3*d - 27*a*a*d*d + 18*a*b*c*d

def H(g):
    return tuple(sum(v*comb(6-2*j,i-j) for j,v in enumerate(g)
                     if 0 <= i-j <= 6-2*j) for i in range(7))

for delete,u in product(range(2),(0,1,7)):
    f = flags(8,u,7-u,16,*caps(16),delete)
    g = gamma(f)
    print("sample delete,u,coatoms,G,H,disc:",delete,u,f[32],g,H(g),disc(g))

# Each chain leaves each component top at most once. Thus at each
# block-density vertex, each gamma coefficient has degree <=3 in
# each side size. Interpolate in s=(q-8)/24, t=(Q-8)/24.
# E is six times the inverse Vandermonde on 0,1,2,3.
E = [(6,0,0,0),(-11,18,-9,2),(6,-15,12,-3),(-1,3,-3,1)]
nodes = [8,32,56,80]
verts = list(product(range(2),repeat=2))
def side(q,vertex):
    a,b = caps(q)
    return q,a*vertex[0],b*vertex[1]

rays = []
for delete,A,B in product(range(2),verts,verts):
    data = [[gamma(flags(*side(q,A),*side(Q,B),delete)) for Q in nodes]
            for q in nodes]
    for i,j in product(range(4),repeat=2):
        g = tuple(sum(E[i][k]*E[j][l]*data[k][l][h]
                      for k,l in product(range(4),repeat=2)) for h in range(4))
        rays.append(((delete,A,B,i,j),g))

# A four-point rank-four side is free, hence has no marked blocks;
# its top loses rank on erasing p. Handle it separately.
for delete,B in product(range(2),verts):
    data = [gamma(flags(4,0,0,*side(Q,B),delete)) for Q in nodes]
    for j in range(4):
        g = tuple(sum(E[j][k]*data[k][h] for k in range(4)) for h in range(4))
        rays.append(((delete,"free4",B,j),g))

print("coefficient cubics:",len(rays),"coordinate minima:",
      [min(g[i] for _,g in rays) for i in range(4)])
def value(g,n,d):
    return ((-g[3]*n+g[2]*d)*n-g[1]*d*d)*n+g[0]*d**3

probes = sorted({Fraction(n,d) for d in range(1,41) for n in range(1,4*d+1)},
                key=lambda x:(x.numerator+x.denominator,x.denominator))
positive,negative = [],[]
for x in probes:
    vals = [value(g,x.numerator,x.denominator) for _,g in rays]
    if min(vals) > 0:
        positive.append(x)
    if max(vals) < 0:
        negative.append(x)
pair = next(((p,n) for p in positive for n in negative if p > n),None)
print("common sign separators (magnitudes):",pair)
if pair:
    for x in pair:
        vals = [value(g,x.numerator,x.denominator) for _,g in rays]
        print("probe", -x, "min,max denominator-cleared values:",min(vals),max(vals))
else:
    for x in map(Fraction,("1","1/2","1/4","1/8","1/16","1/32")):
        vals = [(value(g,x.numerator,x.denominator),str(tag)) for tag,g in rays]
        print(-x,min(vals),max(vals))
```
