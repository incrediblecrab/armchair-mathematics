```python
from itertools import combinations
from functools import lru_cache
from math import prod
from collections import Counter
from hashlib import sha256

names = "ABCDEFXYZ"
pts = [(0,0,1),(1,0,1),(3,0,1),(0,1,1),(2,1,1),(7,1,1),
       (2,1,3),(21,3,10),(19,2,7)]
def det3(a,b,c):
    return (a[0]*(b[1]*c[2]-b[2]*c[1])
            +a[1]*(b[2]*c[0]-b[0]*c[2])
            +a[2]*(b[0]*c[1]-b[1]*c[0]))
def sgn(v): return (v>0)-(v<0)
def mask(I): return sum(1<<i for i in I)
T = {I:sgn(det3(*(pts[i] for i in I))) for I in combinations(range(9),3)}
assert T[6,7,8] == 0
T[6,7,8] = 1
def alternating(i,j,k):
    if len({i,j,k}) < 3: return 0
    return (-1)**((i>j)+(i>k)+(j>k))*T[tuple(sorted((i,j,k)))]
for i,j in combinations(range(9),2):
    T[i,j,9] = next(v for h in (0,1,3) if (v:=alternating(i,j,h)))
chi = lru_cache(None)(alternating)

ngp = 0
for i,j in combinations(range(10),2):
    for J in combinations(range(10),4):
        vals = {(-1)**k*chi(i,j,h)*chi(*(J[:k]+J[k+1:]))
                for k,h in enumerate(J)} - {0}
        assert len(vals) != 1, (i,j,J)
        ngp += 1

lines = [mask(I) for I in combinations(range(9),3) if not chi(*I)]
assert len(lines)==8
lineflats = set()
for i,j in combinations(range(9),2):
    lineflats.add(mask(k for k in range(9) if not chi(i,j,k)))
c = [sum(bool(L>>i&1) for L in lineflats)-1 for i in range(9)]
beta = 3-2*9+sum(L.bit_count()-1 for L in lineflats)
assert (beta,c)==(13,[4]*6+[5]*3)
print("GP relations:",ngp,"line sizes:",Counter(L.bit_count() for L in lineflats),
      "beta:",beta,"class exponents:",c)

def enumerate_dual(m):
    lab = [i for i,h in enumerate(m) for _ in range(h)]+[9]
    n = len(lab)-1
    g, allbits = 1<<n,(2<<n)-1
    D = range(n+1)
    bases = [mask(I) for I in combinations(D,3) if chi(*(lab[i] for i in I))]
    assert all(any(not (b & mask(I)) for b in bases) for I in combinations(D,2))
    circs = set()
    for I in combinations(D,4):
        v = [(-1)**j*chi(*(lab[i] for i in I[:j]+I[j+1:])) for j in range(4)]
        p = mask(i for i,s in zip(I,v) if s>0)
        z = mask(i for i,s in zip(I,v) if s<0)
        if p|z: circs.update(((p,z),(z,p)))
    # These are primal circuits, hence dual cocircuits. In dual rank,
    # z(C) is independent iff the primal support of C spans.
    assert all((p|z).bit_count()==4 and any(b & (p|z)==b for b in bases)
               for p,z in circs if p&g)
    B,nt = {},0
    for p in range(g):
        full = p|g
        cc = [(a,b) for a,b in circs if not ((a & ~full)|(b & full))]
        covered = 0
        for a,b in cc: covered |= a|b
        if covered != allbits: continue
        nt += 1
        if any(not (a&g) for a,b in cc): continue
        faces = {0}
        for a,b in cc:
            s = (a|b)&(g-1)
            faces |= {s|u for u in faces}
        B[p] = faces-{0}
    print("multiplicities",m,"signed cocircuits",len(circs),"feasible topes",nt,
          "bounded",len(B),"bounded tope-face incidences",sum(map(len,B.values())))
    return B,lab[:-1]

base,_ = enumerate_dual([1]*9)
assert len(base)==20
small,lab = enumerate_dual([2,1,1,1,1,1,2,1,1])
def project(s):
    out = 0
    for j,i in enumerate(lab):
        if s>>j&1: out |= 1<<i
    return out
def repeat(p): return mask(j for j,i in enumerate(lab) if p>>i&1)
assert {repeat(p) for p in base} == set(small)
for p,faces in base.items():
    expected = {s for s in range(1<<len(lab)) if project(s) in faces}
    assert small[repeat(p)] == expected
print("Direct two-class expansion: every bounded tope and every face support matched.")

def subset_products(x):
    a = [1]
    for v in x: a += [w*v for w in a]
    return a
def exact_det(a):
    a = [row[:] for row in a]
    n,prev,sign = len(a),1,1
    for k in range(n-1):
        if not a[k][k]:
            j = next((j for j in range(k+1,n) if a[j][k]),None)
            if j is None: return 0
            a[j],a[k] = a[k],a[j]
            sign = -sign
        piv = a[k][k]
        for i in range(k+1,n):
            u = a[i][k]
            for j in range(k+1,n):
                v = a[i][j]*piv-u*a[k][j]
                a[i][j],rem = divmod(v,prev)
                assert not rem
        prev = piv
    return sign*a[-1][-1]

m = [1<<i for i in range(9)]
q,t = 2,4
x = [(-q)**h for h in m]
sep = subset_products(x)
wt = subset_products([v*v-1 for v in x])
B = sorted(base)
S = []
for p in B:
    row = []
    for r in B:
        d = p^r
        v = sep[d]*sum(wt[s] for s in base[p] if not (s&d))
        a,rem = divmod(v,(t-1)**3)
        assert not rem
        row.append(a)
    S.append(row)
lhs = exact_det(S)
def bracket(k): return (t**k-1)//(t-1)
sizes = [sum(m[i] for i in range(9) if L>>i&1) for L in lines]
rhs = bracket(sum(m))**beta*prod(bracket(k) for k in sizes)*prod(
    bracket(h)**e for h,e in zip(m,c))
def fingerprint(v):
    u=abs(v)
    return (sgn(v),u.bit_length(),sha256(u.to_bytes((u.bit_length()+7)//8,"big")).hexdigest())
print("511-label exact determinant: line sizes",sorted(sizes),
      "nonzero entries",sum(bool(v) for row in S for v in row))
print("LHS",fingerprint(lhs),"RHS",fingerprint(rhs),"exact equality",lhs==rhs)
print("Base bounded positive masks in ABCDEFXYZ low-bit-first order:",B)
print("Incident feasible vertex supports (finite masks) in that row order:",
      [[s for s in sorted(base[p]) if s.bit_count()==3] for p in B])
```
