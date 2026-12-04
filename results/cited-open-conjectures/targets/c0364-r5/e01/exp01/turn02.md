```python
from itertools import product
from collections import Counter
from functools import reduce
from math import gcd
from time import monotonic

# Find every possible real vertex, not just lattice points at a few stretches.
# Work in the three crossing blocks A,B,C, with |A|+|B|=|B|+|C|=t.
edges = [(i,j) for p,r in ((0,2),(0,4),(2,4))
         for i in (p,p+1) for j in (r,r+1)]
unit = [tuple(int(i==j) for i in range(12)) for j in range(12)]
corners = unit[4:8] + [tuple(x+y for x,y in zip(a,c))
                       for a in unit[:4] for c in unit[8:]]

def lhs(y):
    # All parameter-dependent inequalities are n.y <= an integer.
    # Setting odd deficits to zero extracts n; only the RHS is changed.
    x = [[0]*6 for _ in range(6)]
    for (i,j),v in zip(edges,y):
        x[i][j] = v
    out = []
    for k in (1,3,5):
        used = sum(x[i][j] for i in range(k) for j in range(k,6))
        x[k-1][k] = -used
        out.append(used)
    for i in range(5):
        for h in range(i+1):
            out.append(sum(x[k][i+1] for k in range(h+1))
                       -sum(x[k][i] for k in range(h)))
        for j in range(i+1,6):
            out.append(sum(x[i][j:])-sum(x[i+1][j+1:]))
    return out

normals = sorted(set(zip(*(lhs(b) for b in unit))))
def dot(a,b):
    return sum(x*y for x,y in zip(a,b))

def arrangement(t,budget):
    start = monotonic()
    V = [tuple(t*x for x in v) for v in corners]
    planes = []
    seen = set()
    for n in normals:
        val = [dot(n,v) for v in V]
        for k in range(min(val)+1,max(val)):
            sig = tuple(v-k for v in val)
            d = reduce(gcd,sig,0)
            if next(v for v in sig if v) < 0:
                d = -d
            key = tuple(v//d for v in sig)
            if key not in seen:
                seen.add(key)
                planes.append((n,k))
    print("cuts",t,"interior slicing planes",len(planes),flush=True)
    # Store every arrangement vertex in primitive homogeneous coordinates.
    # Additional coordinates are signed evaluations of slicing planes.
    points = []
    index = {}
    tight = []
    def register(z):
        key=z[:13]
        idx=index.get(key)
        if idx is None:
            idx=len(points)
            index[key]=idx
            points.append(z)
            tight.append(sum(1<<j for j,v in enumerate(z[1:]) if v==0))
        return idx
    for v in V:
        register((1,)+v+tuple(dot(n,v)-k for n,k in planes))
    cells=[tuple(range(20))]
    processed=(1<<12)-1
    for h in range(len(planes)):
        coord=13+h
        new=[]
        mid={}
        for cell in cells:
            if monotonic()-start>budget:
                print("partial only: completed",h,"planes;",len(points),
                      "vertices found",flush=True)
                return
            pos=[]; neg=[]; zero=[]
            for a in cell:
                s=points[a][coord]
                (pos if s>0 else neg if s<0 else zero).append(a)
            if not (pos and neg):
                new.append(cell)
                continue
            cut=zero[:]
            for a in pos:
                for b in neg:
                    common=tight[a]&tight[b]&processed
                    # An edge is precisely a minimal face with two vertices.
                    if any(c!=a and c!=b and tight[c]&common==common for c in cell):
                        continue
                    k=(a,b)
                    q=mid.get(k)
                    if q is None:
                        p,r=points[a],points[b]
                        u,w=-r[coord],p[coord]
                        z=tuple(u*x+w*y for x,y in zip(p,r))
                        g=reduce(gcd,z[:13])
                        q=register(tuple(v//g for v in z))
                        mid[k]=q
                    cut.append(q)
            assert cut
            new.append(tuple(pos+cut))
            new.append(tuple(neg+cut))
        cells=new
        processed |= 1<<(12+h)
    print("complete: cuts",t,"cells",len(cells),"grid vertex denominators",
          dict(sorted(Counter(z[0] for z in points).items())),flush=True)
    # Any LR polytope containing q must also contain every integer array
    # satisfying n.y <= ceil(n.q) for all these oriented normals.
    def comps(n):
        for a in range(n+1):
            for b in range(n-a+1):
                for c in range(n-a-b+1):
                    yield (a,b,c,n-a-b-c)
    lattice = [a+b+c for j in range(t+1) for b in comps(j)
               for a in comps(t-j) for c in comps(t-j)]
    tables=[]
    for n in normals:
        vals=[dot(n,y) for y in lattice]
        tables.append({k:sum(1<<i for i,v in enumerate(vals) if v<=k)
                       for k in range(min(vals),max(vals)+1)})
    hist=Counter()
    for z in points:
        d,y=z[0],z[1:13]
        if d==1:
            continue
        mask=(1<<len(lattice))-1
        for n,tab in zip(normals,tables):
            mask &= tab[-((-dot(n,y))//d)]
        hist[d,mask.bit_count()]+=1
    print("fractional grid vertices by (denominator, universally forced integer arrays):",
          dict(sorted(hist.items())),flush=True)

arrangement(1,65)
arrangement(2,195)
```
