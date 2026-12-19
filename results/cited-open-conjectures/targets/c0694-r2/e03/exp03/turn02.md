```python
from itertools import permutations, combinations
from collections import Counter
import math
import numpy as np
from sympy import Matrix, ZZ
from sympy.matrices.normalforms import hermite_normal_form

# Project the cover onto J = M11 x S5 on the left. Variables count selected
# K-columns, not selected J-columns: this does not impose extra symmetry.
def cycleperm(n, cycles):
    p = list(range(n))
    for c in cycles:
        for i, j in zip(c, c[1:]+c[:1]):
            p[i-1] = j-1
    return tuple(p)

gens = [cycleperm(11, [list(range(1,12))]),
        cycleperm(11, [[3,7,11,8], [4,10,5,6]])]
W = [tuple(range(11))]
seen = set(W)
for w in W:
    for s in gens:
        z = tuple(s[i] for i in w)
        if z not in seen:
            W.append(z)
            seen.add(z)
assert len(W) == 7920
assert all(tuple((a*x+b)%11 for x in range(11)) in seen
           for a in (1,3,4,5,9) for b in range(11))
norm = {tuple(w.index(i) for i in range(4)): w for w in W}
assert len(norm) == 7920

H = []
for a,b,c,d in permutations(range(1,16),4):
    if c == a^b or d in (a^b,a^c,b^c,a^b^c):
        continue
    L = [0]
    for v in (a,b,c,d):
        L += [x^v for x in L]
    H.extend([[x^v for x in L] for v in range(16)])
H = np.array(H,dtype=np.uint8)
assert len(H)==322560

# A J-left coset is encoded by a five-set of outputs and, on its complement,
# the list of preimages modulo value renaming by the sharply 4-transitive W.
seeds = [(0,1,2,4,8),(0,1,2,3,4)]
suffix = list(permutations(range(4,11)))
perm11 = [(0,1,2,3)+p for p in suffix]
index = {p:i for i,p in enumerate(perm11)}
to_seed = {}
orbit_id = []
reps = []
sizes = []
for j,S in enumerate(seeds):
    C = tuple(i for i in range(16) if i not in S)
    bits = (1 << H[:,S].astype(np.int32)).sum(axis=1)
    masks, first = np.unique(bits,return_index=True)
    for mask,f in zip(masks,first):
        assert int(mask) not in to_seed
        # H[f] sends the seed to the observed set. Reading the inverse
        # permutation at its images transports that observed set back.
        to_seed[int(mask)] = (j,tuple(map(int,H[f,list(C)])))
    stab = H[bits==sum(1<<i for i in S)]
    actions = [tuple(C.index(int(h[i])) for i in C) for h in stab]
    ids = [-1]*5040
    for start,p in enumerate(perm11):
        if ids[start]>=0:
            continue
        oid = len(reps)
        orbit = set()
        for act in actions:
            v = tuple(p[i] for i in act)
            w = norm[v[:4]]
            orbit.add(index[tuple(w[x] for x in v)])
        for ix in orbit:
            assert ids[ix] == -1
            ids[ix] = oid
        inv = [None]*16
        for i,v in zip(C,p):
            inv[i] = v
        for i,v in zip(S,range(11,16)):
            inv[i] = v
        reps.append(inv)
        num,rem = divmod(len(orbit)*len(masks)*7920*120,2*55*len(H))
        assert not rem
        sizes.append(num)
    orbit_id.append(ids)
assert len(to_seed)==math.comb(16,5) and sum(sizes)==589680

def identify(inv):
    m = sum(1<<i for i,v in enumerate(inv) if v>=11)
    j,C = to_seed[m]
    v = tuple(inv[i] for i in C)
    w = norm[v[:4]]
    return orbit_id[j][index[tuple(w[x] for x in v)]]

n = len(reps)
A = np.zeros((n,n),dtype=np.int64)
for j,g in enumerate(reps):
    assert identify(g)==j
    for u,v in combinations(range(16),2):
        h = g.copy()
        h[u],h[v] = h[v],h[u]
        A[identify(h),j] += 1
q = np.array(sizes,dtype=np.int64)
assert (A.sum(axis=0)==120).all() and (A@q==120*q).all()
assert np.array_equal(A*q,(A*q).T)
print("Projected J blocks:",n,"K-columns per block:",sorted(Counter(sizes).items()),flush=True)
print("Testing necessary integer system A y=q, 0<=y<=q, sum(y)=4914",flush=True)

# A modular dual certificate is w A=0, w q !=0 in F_p.
def modular(p):
    m = np.concatenate((A.copy(),q[:,None],np.eye(n,dtype=np.int64)),axis=1)%p
    r = 0
    for c in range(n):
        nz = np.flatnonzero(m[r:,c])
        if not len(nz): continue
        u = r+int(nz[0])
        m[[u,r]]=m[[r,u]]
        m[r] = m[r]*pow(int(m[r,c]),-1,p)%p
        z = m[:,c].copy()
        z[r] = 0
        m[:] = (m-z[:,None]*m[r])%p
        r+=1
    for row in m[r:]:
        if row[n]:
            w = row[n+1:]
            assert not (w@A%p).any() and int(w@q)%p
            return r,int(w@q)%p,[(i,int(x)) for i,x in enumerate(w) if x]
    return r,None,None

for p in (2,3,5,7,11,13):
    print("prime",p,"(rank, obstruction residue, nonzero weights):",modular(p),flush=True)
if n<=250:
    a = Matrix(A.tolist())
    b = Matrix(sizes)
    h = hermite_normal_form(a)
    h2 = hermite_normal_form(a.row_join(b))
    print("rational rank:",h.cols,"integral-lattice membership:",h==h2,flush=True)
np.savez_compressed("square55_m11_projection.npz",A=A,q=q,reps=np.array(reps))
```
