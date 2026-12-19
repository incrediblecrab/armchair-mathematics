```python
from collections import Counter
from fractions import Fraction as Q
from itertools import combinations
from math import gcd, lcm, prod
import random
import numpy as np
from sympy import Matrix
from sympy.matrices.normalforms import hermite_normal_form
from sympy.combinatorics import Permutation, PermutationGroup

I = np.eye(24, dtype=np.int32)
E = 8*I
idx = np.arange(24, dtype=np.uint8)
wt = 1 << idx.astype(np.int32)
degrees = (98280, 8386560, 8292375)
G = 2**21 * 3**9 * 5**4 * 7**2 * 11 * 13 * 23
def bits(w):
    return [j for j in range(24) if w >> j & 1]
def vec(w):
    return np.array([w >> j & 1 for j in range(24)], dtype=np.int32)

words = [0]
poly = sum(1 << j for j in (11,9,7,6,5,1,0))
for j in range(12):
    u = poly << j
    u |= (u.bit_count() % 2) << 23
    words += [v ^ u for v in words]
octads = sorted(w for w in words if w.bit_count() == 8)
odd = np.ones(24, dtype=np.int32)
odd[0] = -3
raw = np.vstack([E, 4*(I[1:]-I[0]), [2*vec(words[1<<i]) for i in range(12)], odd])
BB = hermite_normal_form(Matrix(raw.T)).T
B = np.array(BB, dtype=np.int32)
Bi = np.array(8*BB.inv(), dtype=np.int32)
assert np.array_equal(B@Bi,E)
X = E.copy()
for w in [15] + [w^15 for w in octads if w&15 == 15]:
    ij = bits(w)
    X[np.ix_(ij,ij)] -= 4
X[:4] *= -1

minus = np.zeros(1<<24, dtype=bool)
def addmins(S):
    y = S@Bi
    assert not (y%8).any()
    minus[((y//8)&1)@wt] = True
for i,j in combinations(range(24),2):
    addmins(np.array([4*(I[i]+I[j]),4*(I[i]-I[j])]))
sign8 = np.array([[1-2*(m>>j&1) for j in range(8)]
                  for m in range(0,256,2) if m.bit_count()%2==0], dtype=np.int32)
for w in octads:
    S = np.zeros((64,24), dtype=np.int32)
    S[:,bits(w)] = 2*sign8
    addmins(S)
sg = np.array([1-2*vec(w) for w in words])
for i in range(24):
    S = sg.copy()
    S[:,i] *= -3
    addmins(S[S[:,0]>0])
assert minus.sum() == degrees[0]

def fixed(x):
    Y = B@x@Bi
    assert not (Y%64).any()
    rows = (((Y//64)&1)^I)@wt
    piv = {}
    null = []
    for i,r in enumerate(rows):
        z,u = int(r),1<<i
        while z:
            p = z.bit_length()-1
            if p not in piv:
                piv[p] = z,u
                break
            v,w = piv[p]
            z,u = z^v,u^w
        if not z:
            null.append(u)
    if len(null)==24:
        return degrees
    vs = np.array([0],dtype=np.int32)
    for u in null:
        vs = np.concatenate((vs,vs^u))
    a = int(minus[vs].sum())
    b = 0
    for v in np.array_split(vs, max(1,len(vs)//8192)):
        y = ((v[:,None]>>idx)&1)@B
        b += int((((y*y).sum(axis=1)//16)&1).sum())
    return a,b,len(vs)-1-a-b

# Compute the entire frame-fixing part by enumerating in H=2^11:M24.
# Construct an extra Mathieu permutation from a conjugated Golay sign change.
T = np.array([(j+1)%23 for j in range(23)]+[23],dtype=np.uint8)
J = np.array([23]+[(-pow(j,-1,23))%23 for j in range(1,23)]+[0],dtype=np.uint8)
for w in octads:
    A = X@np.diag(1-2*vec(w))@X//8
    if np.all((abs(A)==8).sum(axis=1)==1):
        U = abs(A).argmax(axis=1).astype(np.uint8)
        if sum(U==idx)==8:
            break
else:
    raise AssertionError("no octad involution")
mgens = [T,J,U]
M = PermutationGroup([Permutation(h.tolist()) for h in mgens])
assert M.order()==244823040 and M.order()*2048*degrees[2]==G

def cycles(p):
    seen = set()
    cy = []
    for i in range(24):
        if i not in seen:
            L = []
            j = i
            while j not in seen:
                L.append(j)
                seen.add(j)
                j = int(p[j])
            cy.append(L)
    return sorted(cy,key=len,reverse=True)
def ppow(cy,a):
    h = idx.copy()
    for c in cy:
        for i,j in enumerate(c):
            h[j] = c[(i+a)%len(c)]
    return h

def chain(base):
    base,strong = M.schreier_sims_incremental(base=list(base))
    gs = np.array([h.array_form for h in strong],dtype=np.uint8).reshape(-1,24)
    levels = []
    for b in base:
        tr = {b:idx}
        queue = [b]
        for j in queue:
            for h in gs:
                k = int(h[j])
                if k not in tr:
                    tr[k] = h[tr[j]]
                    queue.append(k)
        gs = gs[gs[:,b]==b]
        if len(tr)>1:
            levels.append((list(tr.values()),np.all(gs==idx,axis=0)))
    assert prod(len(tr) for tr,_ in levels)==M.order()
    return levels

rng = random.Random(89325)
trans = [tr for tr,_ in chain(idx.tolist())]
reps = {}
for _ in range(6500):
    p = idx.copy()
    for tr in trans:
        p = p[rng.choice(tr)]
    cy = cycles(p)
    n = lcm(*(len(c) for c in cy))
    for k in range(1,n+1):
        if n%k: continue
        shape = tuple(sorted((len(c)//gcd(k,len(c)) for c in cy
                              for _ in range(gcd(k,len(c)))),reverse=True))
        if shape not in reps:
            reps[shape] = ppow(cy,k)
print("M24 cycle shapes found",len(reps),flush=True)

# Branch through a stabilizer chain to find exactly the conjugators p -> p^a.
def conjugators(cy,lev,a):
    ps = [ppow(cy,a*k) for k in range(25)]
    lens = idx.copy()
    for c in cy:
        lens[c] = len(c)
    hs = idx[None,:]
    for tr,known in lev:
        out = []
        checks = []
        for c in cy:
            ix = [i for i,j in enumerate(c) if known[j]]
            if ix:
                i = ix[0]
                checks.append((c[i],0,len(c)))
                checks.extend((c[i],j-i,c[j]) for j in ix[1:])
        for t in tr:
            v = hs[:,t].T.copy().T
            for z,k,j in checks:
                ok = lens[v[:,z]]==j if k==0 else ps[k][v[:,z]]==v[:,j]
                if not ok.all():
                    v = v[ok]
                    if not len(v): break
            if len(v): out.append(v)
        if not out:
            return np.empty((0,24),dtype=np.uint8)
        hs = np.concatenate(out)
    assert np.all(hs[:,ppow(cy,1)]==ps[1][hs])
    return hs

K = np.array(sorted(w for w in words if w < 1<<23),dtype=np.int32)
assert len(K)==2048
KB = (K[:,None]>>idx)&1
def pull(p):
    t = KB[:,p]@wt
    t ^= (t>>23)*((1<<24)-1)
    assert np.array_equal(K[np.searchsorted(K,t)],t)
    return t

totalM = Q(0)
dist = Counter()
for shape,p in sorted(reps.items(),key=lambda z:(lcm(*z[0]),z[0])):
    cy = cycles(p)
    n = lcm(*shape)
    if n==1:
        pmass = Q(1,int(M.order()))
        centgens = mgens
    else:
        lev = chain([i for c in cy for i in c])
        cent = conjugators(cy,lev,1)
        C = len(cent)
        units = [a for a in range(1,n) if gcd(n,a)==1]
        image = 0
        for a in units:
            hcount = C if a==1 else len(conjugators(cy,lev,a))
            assert hcount in (0,C)
            image += bool(hcount)
        pmass = Q(len(units),image*C)
        centgens = [cent[j] for j in rng.sample(range(C),min(16,C))]
    totalM += pmass
    # In a signed-permutation coset, sign conjugation identifies signs
    # modulo (1-p)K. Group further by any subgroup of C_M(p).
    ds = np.unique(K^pull(p))
    leader = np.bitwise_xor(K[:,None],ds).min(axis=1)
    roots,counts = np.unique(leader,return_counts=True)
    loc = np.searchsorted(K,roots)
    perms = []
    for h in centgens:
        v = pull(h)[loc]
        perms.append(np.searchsorted(roots,leader[np.searchsorted(K,v)]))
    pending = set(range(len(roots)))
    done = 0
    while pending:
        r = min(pending)
        orb = [r]
        pending.remove(r)
        for t in orb:
            for h in perms:
                u = int(h[t])
                if u in pending:
                    pending.remove(u)
                    orb.append(u)
        mult = int(counts[orb].sum())
        done += mult
        x = (1-2*vec(int(roots[r])))[:,None]*E[p]
        f = fixed(x)
        assert f[2]>0
        dist[f] += pmass*mult/2048
    assert done==2048
assert totalM==sum(dist.values())==1, totalM
print("M24 rational class masses sum to 1; frame-stabilizer fixed triples",len(dist),flush=True)

# A G-class fixing c frames has H-mass exactly c times its G-mass.
# All generators of a cyclic permutation packet have the same distribution:
# take a power coprime to 2n, a bijection on the corresponding signed lifts.
d = {f:v/f[2] for f,v in dist.items()}
pos = [sum(v for f,v in d.items() if f[i]) for i in range(3)]
mom = [sum(v*f[i] for f,v in d.items()) for i in range(3)]
assert mom[2]==1
frame_delta = 1-pos[2]
print("FRAME delta, derangements, gap",frame_delta,frame_delta*G,frame_delta-Q(89,325))
print("G mass fixing both orbit i and some frame:",*[str(v) for v in pos])
print("E[fix_i ; no fixed frame]:",*[str(1-v) for v in mom])
print("EXACT FRAME DATA", sorted((f,str(v)) for f,v in d.items()),flush=True)
```
