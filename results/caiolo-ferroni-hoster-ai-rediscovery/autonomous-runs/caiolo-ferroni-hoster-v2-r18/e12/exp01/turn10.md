```python
from functools import lru_cache
from math import comb, perm
import numpy as np
import sympy as sp

def flag_gamma(f, rank, augmented=False):
    beta = list(map(int, f))
    for j in range(rank-1):
        for m in range(1 << (rank-1)):
            if m & (1 << j):
                beta[m] -= beta[m ^ (1 << j)]
    assert min(beta) >= 0
    degree = rank if augmented else rank-1
    g = [0]*(degree//2+1)
    for S in range(1 << (rank-1 if augmented else rank-2)):
        if not (S & (S << 1)):
            g[S.bit_count()] += beta[(len(f)-1) ^ S]
    return g

def lift_flags(f, r, Q):
    out = []
    for m in range(1 << r):
        R = [j+1 for j in range(r) if m & (1 << j)]
        total = 0
        for split in range(len(R)+1):
            k = R[split-1] if split else 0
            projected = set(R[:split]) | {j-1 for j in R[split:]}
            mask = sum(1 << (j-1) for j in projected if 0 < j < r)
            total += Q**k*f[mask]
        out.append(total)
    return out

def sturm(g):
    t = sp.symbols("t")
    p = sp.Poly.from_list(g[::-1], t, domain=sp.QQ)
    seq = p.sqf_part().sturm()
    def var(v):
        signs = [z > 0 for z in v if z]
        return sum(a != b for a,b in zip(signs,signs[1:]))
    return (p.degree(), p.gcd(p.diff()).degree(),
            var([z.LC()*(-1)**z.degree() for z in seq]), var([z.TC() for z in seq]))

def vector_rank(vs):
    piv = {}
    for v in vs:
        while v:
            k = v.bit_length()
            if k not in piv:
                piv[k] = v
                break
            v ^= piv[k]
    return len(piv)

def actual_binary_flags(cols, r):
    # Enumerate intersections with every ambient linear hyperplane, then
    # count flags of the resulting individual flats without using cone types.
    n = len(cols)
    assert vector_rank(cols) == r and perm(n,r) < 2**63
    flats = {(1 << n)-1}
    for normal in range(1,1 << r):
        h = sum(1 << j for j,v in enumerate(cols) if (normal & v).bit_count()%2 == 0)
        flats.update([u & h for u in flats])
    levels = [[] for _ in range(r+1)]
    for u in flats:
        k = vector_rank(v for i,v in enumerate(cols) if u & (1 << i))
        levels[k].append(u)
    levels = [np.array(ls,dtype=np.int64) for ls in levels]
    contain = {}
    for j in range(1,r):
        for k in range(1,j):
            small = levels[k][None,:]
            contain[k,j] = ((levels[j][:,None] & small) == small).astype(np.int8)
    f = [0]*(1 << (r-1))
    f[0] = 1
    def visit(mask, k, v):
        for j in range(k+1,r):
            u = np.ones(len(levels[j]),dtype=np.int64) if k==0 else contain[k,j] @ v
            m = mask | (1 << (j-1))
            f[m] = int(u.sum())
            visit(m,j,u)
    visit(0,0,None)
    return f,[len(ls) for ls in levels]

spike = [v for j in range(6) for v in (1 << j, (1 << j)^63)]
cone = [64]+[v for u in spike for v in (u,u|64)]
f,nb = actual_binary_flags(spike,6)
fc,nc = actual_binary_flags(cone,7)
assert fc == lift_flags(f,6,2)
g = flag_gamma(fc,7)
assert g == [9920,288115,726806,149795]
print("direct binary spike cone, no flat-type model: points",len(cone),"flat counts",nc,
      "full flags",fc[-1],"all 64 flag entries match lifts; gamma",g,"Sturm",sturm(g),flush=True)

# Independent dual PG(3,2) computation: literal dual rank on all 2^15
# subsets. Subset zeta transforms count chains of these individual flats.
cols = list(range(1,16))
n = len(cols); E = (1 << n)-1; r = n-4
assert perm(n,r) < 2**63
primal = [vector_rank(v for j,v in enumerate(cols) if m & (1 << j)) for m in range(E+1)]
rk = np.array([m.bit_count()-4+primal[E^m] for m in range(E+1)])
flat = np.array([all(rk[m|1<<j] > rk[m] for j in range(n) if not m & (1<<j))
                 for m in range(E+1)])
select = [(rk==j) & flat for j in range(r+1)]
fd = [0]*(1 << (r-1))
fd[0] = 1
def walk(mask,k,z):
    for j in range(k+1,r):
        v = z*select[j]
        m = mask | (1 << (j-1))
        fd[m] = int(v.sum())
        if j<r-1:
            for i in range(n):
                b = v.reshape(-1,2,1 << i)
                b[:,1,:] += b[:,0,:]
            walk(m,j,v)
walk(0,0,np.ones(E+1,dtype=np.int64))
J = flag_gamma(fd,r,True)
gd = flag_gamma(lift_flags(fd,r,2),r+1)
assert J == [511,655286,32154347,263482645,464726543,138150926]
assert gd == [1046528,1382078355,72336577584,648694295817,1283758154537,438544999205]
print("uncompressed PG(3,2) dual: base flat counts",[int(a.sum()) for a in select],
      "full flags",fd[-1],"all 1024 base flag counts -> 2048 cone flag counts;",
      "J and Q=2 gamma match inversion; Sturm",sturm(J),sturm(gd),flush=True)

@lru_cache(None)
def gaussian(n,k,q):
    if k<0 or k>n: return 0
    if k in (0,n): return 1
    return gaussian(n-1,k-1,q)+q**k*gaussian(n-1,k,q)

q=11
# Inclusion-exclusion over the nine deleted hyperplanes, explicitly
# computing the dimension of their common kernel in three disjoint planes.
normals = [(i,j) for i,s in enumerate((5,2,2)) for j in range(s)]
survive = [0]*7
for m in range(1 << len(normals)):
    d = 6-sum(min(2,sum((m>>h)&1 for h,(b,j) in enumerate(normals) if b==i))
              for i in range(3))
    for k in range(1,7):
        survive[k] += (-1)**m.bit_count()*gaussian(d,k,q)
fp=[1]
for m in range(1,32):
    ranks=[j+1 for j in range(5) if m & (1 << j)]
    z=survive[ranks[0]]
    for i,j in zip(ranks,ranks[1:]): z *= gaussian(6-i,j-i,q)
    fp.append(z)
J=flag_gamma(fp,6,True)
gp=flag_gamma(lift_flags(fp,6,11),7)
assert J==[1428350390009446,1023324259858817,169757563565835,3578267261801]
assert gp==[2530409845275524165206,1838407836292556054583,313115557298917194497,6920573776573520307]
print("q=11 pencil (5,2,2): all cone flag counts give gamma",gp,
      "Sturm J,Q=11",sturm(J),sturm(gp),flush=True)
```
