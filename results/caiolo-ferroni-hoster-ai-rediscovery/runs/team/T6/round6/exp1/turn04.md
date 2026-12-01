```python
from collections import Counter
from itertools import product, combinations
from math import comb, prod
import numpy as np
import sympy as sp

t = sp.Symbol("t")

def gamma(h):
    d = len(h)-1
    v = list(h)
    p = []
    for j in range(d//2+1):
        p.append(v[j])
        for k in range(d-2*j+1):
            v[k+j] -= p[-1]*comb(d-2*j,k)
    assert not any(v)
    return tuple(p)

def variations(p):
    P = sp.Poly.from_list(p[::-1],t,domain=sp.QQ)
    Q = P.sqf_part()
    chain = Q.sturm()
    def changes(seq):
        s = [sp.sign(z) for z in seq if z]
        return sum(x!=y for x,y in zip(s,s[1:]))
    v = (changes([f.LC()*(-1)**f.degree() for f in chain]),
         changes([f.TC() for f in chain]),
         changes([f.LC() for f in chain]))
    assert Q.degree()==P.degree()==v[0]-v[1] and v[1]==v[2]
    return v

def append_term(diff,f,gap,mult,top):
    w = mult if gap%2 else -mult
    for j,z in enumerate(f):
        diff[j] += w*z
        diff[j+gap+1-top] -= w*z

def integrate(diff):
    for j in range(1,len(diff)):
        diff[j] += diff[j-1]
    assert diff[-1]==0
    return tuple(diff[:-1])

booleanF = [(1,)]
for r in range(1,25):
    diff = [0]*(r+2)
    for k in range(r):
        append_term(diff,booleanF[k],r-k,comb(r,k),False)
    booleanF.append(integrate(diff))

def direct(n,blocks):
    # Count concrete subflats of each flat from the dual rank oracle,
    # compressing only permutations of points with identical incidences.
    assert all(len(s&u)<=1 for s,u in combinations(blocks,2))
    E = set(range(n))
    assert all(3<=len(s)<n and s<=E for s in blocks)
    types = Counter(tuple(j for j,s in enumerate(blocks) if e in s)
                    for e in range(n))
    tags, sizes = tuple(types), tuple(types.values())
    shape = tuple(a+1 for a in sizes)
    cardinal = np.zeros(shape,dtype=np.int16)
    for axis,a in enumerate(sizes):
        dims = [1]*len(sizes)
        dims[axis] = a+1
        cardinal += np.arange(a+1,dtype=np.int16).reshape(dims)
    # |F|-3+r_N(E\F). A complement of size >=3 is nonspanning
    # precisely when it is contained in a listed block.
    rank = cardinal-3+np.minimum(3,n-cardinal)
    for j in range(len(blocks)):
        sub = tuple(slice(None) if j in tag else a
                    for a,tag in zip(sizes,tags))
        rank[sub] = cardinal[sub]-3+np.minimum(2,n-cardinal[sub])
    flat = np.ones(shape,dtype=bool)
    for axis in range(len(shape)):
        f,r = flat.swapaxes(0,axis),rank.swapaxes(0,axis)
        f[:-1] &= r[:-1]<r[1:]
    R = n-3
    indep = flat & (rank==cardinal)
    dep = flat & ~indep
    ids = np.flatnonzero(dep)
    coords = [tuple(map(int,c)) for c in zip(*np.unravel_index(ids,shape))]
    ranks = list(map(int,rank.ravel()[ids]))

    # Weighted subset zeta transform. Counts never exceed 2^n.
    below = []
    for k in range(R):
        arr = (indep & (rank==k)).astype(np.int64)
        for axis,a in enumerate(sizes):
            z = arr.swapaxes(0,axis)
            for j in range(a,0,-1):
                for b in range(j):
                    z[j] += comb(j,b)*z[b]
        below.append(arr.ravel()[ids].tolist())

    rows = []
    for idx in sorted(range(len(ids)),key=ranks.__getitem__):
        u,r = coords[idx],ranks[idx]
        top = u==sizes
        if r==0:
            rows.append((u,r,(1,)))
            continue
        diff = [0]*(r+2-int(top))
        for k in range(r):
            if (w:=below[k][idx]):
                append_term(diff,booleanF[k],r-k,w,top)
        for v,k,f in rows:
            if k<r and all(b<=a for a,b in zip(u,v)):
                w = prod(comb(a,b) for a,b in zip(u,v) if 0<b<a)
                append_term(diff,f,r-k,w,top)
        h = integrate(diff)
        assert h==h[::-1]
        if top:
            return h
        rows.append((u,r,h))
    raise AssertionError("no top flat")

def blend(U,counts,singles):
    return tuple(z+sum(k*(singles[m][j]-z) for m,k in counts.items())
                 for j,z in enumerate(U))

for n in range(15,25):
    a,b,c,d = range(n-4,n)
    near = [set(range(n-2)),{0,n-2,n-1}]
    mixed = [set(range(n-4)),{0,a,b,c},{1,d,a},{2,d,b},{3,d,c}]
    U = direct(n,[])
    singles = {m:direct(n,[set(range(m))]) for m in {3,4,n-4,n-2}}
    results = []
    for blocks in [near,mixed]:
        h = direct(n,blocks)
        assert h==blend(U,Counter(map(len,blocks)),singles)
        p = gamma(h)
        results.append((p,variations(p)))
    print("n",n,"direct extremizers match both histogram polynomials; Sturm",
          [v for _,v in results],flush=True)
    if n==24:
        print("n=24 exact extremal Gammas (ascending):",
              [p for p,_ in results],flush=True)

# F4 = F2[z]/(z^2+z+1), with binary polynomial encoding.
def mul(a,b):
    v = (a if b&1 else 0)^((a<<1) if b&2 else 0)
    return v^7 if v&4 else v

plane = [p for p in product(range(4),repeat=3)
         if next((x for x in p if x),0)==1]
points = [p for p in plane if sum(bool(x) for x in p)!=1]
blocks = [{j for j,(x,y,z) in enumerate(points)
           if (mul(x,a)^mul(y,b)^mul(z,c))==0} for a,b,c in plane]
counts = Counter(map(len,blocks))
assert len(points)==18 and counts=={3:3,4:9,5:9}
h = direct(18,blocks)
U = direct(18,[])
assert h==blend(U,counts,{m:direct(18,[set(range(m))]) for m in counts})
print("punctured PG(2,4): exact H* ascending",h,
      "Gamma",gamma(h),"Gamma Sturm",variations(gamma(h)),flush=True)
```
