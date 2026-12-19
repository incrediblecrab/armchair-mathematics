```python
from functools import cache
from math import comb

# Extend the same test to every c=(A,B,A+B), s=A+B, A,B positive.
# Swapping A,B reverses the common net-flow index and interchanges
# H_10,H_01, so it suffices to consider A>=B.
def window(p, cap, step):
    out = [0] * (len(p) + cap*step)
    width = (cap+1)*step
    for i in range(len(out)):
        out[i] = ((out[i-step] if i >= step else 0)
                  + (p[i] if i < len(p) else 0)
                  - (p[i-width] if 0 <= i-width < len(p) else 0))
    return out

@cache
def direct(g, A, B):
    def H(i, j):
        p = [1]
        for cap, typ in ((A, i), (B, j)):
            for step in ((3,) if typ else (1, 1, 1)):
                p = window(p, cap, step)
        return p
    if g == 0:
        return sum(z**3 for z in H(0, 0))
    if g == 1:
        return sum(z**3 for z in H(1, 1))
    if g == 2:
        return sum(x*y*z for x,y,z in zip(H(1,1), H(1,0), H(0,1), strict=True))
    return ((A+1)*(B+1))**3

def differences(tri):
    # Entry (i,j) of the result is Delta_x^i Delta_y^j f(0,0).
    out = []
    while tri:
        row = tri[0]
        c = []
        while row:
            c.append(row[0])
            row = [y-x for x,y in zip(row, row[1:])]
        out.append(tuple(c))
        tri = [[y-x for x,y in zip(p,r)] for p,r in zip(tri,tri[1:])]
    return tuple(out)

def triangle(d, fun):
    return [[fun(x,y) for y in range(d+1-x)] for x in range(d+1)]

@cache
def basis(n, d):
    return tuple(comb(n,i) for i in range(d+1))

def evaluate(C, x, y):
    d = len(C)-1
    v = basis(y,d)
    return sum(a*sum(b*c for b,c in zip(v,row))
               for a,row in zip(basis(x,d),C) if a)

# A vertex of the 3-node flow box is obtained by freeing a spanning
# tree and putting all remaining arcs at bounds. Tree feasibility can
# change only at i*A+j*B=0: a tree cut isolates one node, with three
# entering and three leaving arcs of EACH capacity, so |i|,|j|<=3.
# In each closed sector P(u*U+v*W)=u*P(U)+v*P(W): every interior
# vertex tree is feasible at both endpoints and its solution is linear.
# Averaging over <g> gives the same Minkowski identity for fixed loci.
# Multivariate Ehrhart thus gives total degree <=dim(P^g) and period
# dividing 3 in each parameter (fixed vertices are orbit averages).
rays = [(1,0), (3,1), (2,1), (3,2), (1,1)]
degrees, periods = (16,4,8), (1,3,3)
det = []
for trace in (17,-1,5,2):
    pairs = (17-trace)//3
    d = [1]
    for fac in [[1,-1]]*(17-2*pairs) + [[1,1,1]]*pairs:
        out = [0]*(len(d)+len(fac)-1)
        for i,a in enumerate(d):
            for j,b in enumerate(fac):
                out[i+j] += a*b
        d = out
    det.append([(3*i,c) for i,c in enumerate(d) if c])

def split(e,z,b,a):
    nums = (e+2*z+6*b+18*a, e+2*z+6*b-9*a, e+2*z-3*b, e-z)
    ds = (27,27,27,9)
    assert all(n%d==0 for n,d in zip(nums,ds))
    return tuple(n//d for n,d in zip(nums,ds))

for U,W in zip(rays,rays[1:]):
    assert U[0]*W[1]-U[1]*W[0] == 1
    def caps(u,v):
        return U[0]*u+W[0]*v, U[1]*u+W[1]*v
    models = {}
    for g,(d,p) in enumerate(zip(degrees,periods)):
        for r in range(p):
            for s in range(p):
                models[g,r,s] = differences(triangle(d,
                    lambda x,y: direct(g,*caps(r+p*x,s+p*y))))
    def counts(u,v):
        result = []
        for g,p in enumerate(periods):
            x,r = divmod(u,p)
            y,s = divmod(v,p)
            result.append(evaluate(models[g,r,s],x,y))
        A,B = caps(u,v)
        return (*result, ((A+1)*(B+1))**3)
    # Off-grid verification on each residue, including sector boundaries.
    for u,v in [(29+r,31+s) for r in range(3) for s in range(3)]+[(38,0),(0,38)]:
        assert counts(u,v) == tuple(direct(g,*caps(u,v)) for g in range(4))
    def mults(u,v):
        F = [counts(m*u,m*v) for m in range(51)]
        return [split(*(sum(c*F[k-i][g] for i,c in det[g] if i<=k)
                        for g in range(4))) for k in range(51)]
    # Cover u>=0, v>=1. Adjacent rays are unimodular, and the previous
    # sector includes any omitted shared ray. No rank-drop axis is tested.
    signs = [0,0,0]
    bad, smallest_sample, smallest_positive = [], None, None
    samples = {}
    for r in range(3):
        for s in (1,2,3):
            values = triangle(16, lambda x,y: mults(r+3*x,s+3*y))
            for k in range(51):
                for h in range(4):
                    grid = [[entry[k][h] for entry in row] for row in values]
                    C = differences(grid)
                    for i,row in enumerate(C):
                        for j,z in enumerate(row):
                            signs[(z>0)-(z<0)+1] += 1
                            if z < 0 and len(bad)<4:
                                bad.append((r,s,k,h,i,j,z))
                            if z>0 and (smallest_positive is None or z<smallest_positive):
                                smallest_positive = z
                    m = min(map(min,grid))
                    if smallest_sample is None or m<smallest_sample:
                        smallest_sample = m
            A,B = caps(r,s)
            if (A,B) in ((1,1),(2,1),(3,1),(3,2)):
                samples[A,B] = (values[0][0][4],values[0][0][49:51])
    print("sector",U,W,"Newton coefficients [negative,zero,positive]",signs,
          "min positive",smallest_positive,"min sampled multiplicity",smallest_sample,
          "first negative Newton coefficients",bad,"checks",samples,flush=True)
```
