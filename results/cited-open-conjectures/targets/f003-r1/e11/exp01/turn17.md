```python
from collections import Counter
from itertools import permutations, product, islice
import numpy as np
from sympy import factorint

# The centralizer of a fixed-point-free Leech isometry omega of order 3
# is 6.Suz. Construct 3^5:M11 inside its simple quotient, then test
# conjugate powers on EVERY order-three element of a full Sylow subgroup.
suz = 448345497600
C = np.zeros((6,6), dtype=np.int16)
C[:5,5] = C[5,:5] = 1
for i in range(5):
    for j in range(5):
        if i != j:
            C[i,j] = 1 if (i-j)%5 in (1,4) else -1
G = np.hstack((np.eye(6,dtype=np.int16), C)) % 3
coeffs = np.array(list(product(range(3),repeat=6)),dtype=np.int16)
K = coeffs @ G % 3
f = next(a for a in K if np.all(a))
# Change coordinate signs so that the simultaneous shift word is all ones.
G = (f[:6,None]*G*f) % 3
K = coeffs @ G % 3
assert np.array_equal(G[:,:6], np.eye(6,dtype=np.int16))
assert np.all(G@G.T%3==0)
weights = Counter(np.count_nonzero(a) for a in K)
assert weights == {0:1,6:264,9:440,12:24}
assert np.any(np.all(K==1,axis=1))

# In the Leech p-neighbor of A2^12 from turn 14, shifts by K and
# coordinate block permutations preserving K centralize simultaneous
# rotation omega. No nonidentity block permutation is a scalar, and a
# shift is scalar exactly for a constant word. Thus K/<1> acts faithfully.
# Check the shift criterion on the neighbor explicitly for generating words.
rho = np.tile(np.array([-1,0,1],dtype=np.int16),(12,1))
def glue(z3):  # z3 = 3*z; membership in the Niemeier overlattice
    if np.any(z3.sum(axis=1)) or np.any((z3-z3[:,:1])%3):
        return False
    a = z3[:,0]%3
    return np.array_equal(a[:6]@G%3,a)
for a in G:
    moved = np.array([np.roll(v,int(t)) for v,t in zip(rho,a)])
    assert glue(moved-rho)  # (shift(rho)-rho)/3 is in the Niemeier lattice
for x in range(3):
    assert np.array_equal(np.roll(rho,x,axis=1),np.array([np.roll(v,x) for v in rho]))
assert (rho*rho).sum()==24

# Enumerate the unsigned block permutations exactly using the images of
# the first six independent code columns, not a random M11 generating set.
base3 = 3**np.arange(6)
labels = np.full(729,-1,dtype=np.int16)
labels[base3@G] = np.arange(12)
it = permutations(range(12),6)
parts = []
while chunk := list(islice(it,8192)):
    a = np.asarray(chunk,dtype=np.int16)
    matrices = G.T[a].transpose(0,2,1)
    more = labels[base3@(matrices@G[:,6:]%3)]
    p = np.hstack((a,more))
    ok = np.all(np.sort(p,axis=1)==np.arange(12),axis=1)
    parts.append(p[ok].astype(np.uint8))
M = np.concatenate(parts)
assert len(M)==7920 and len({p.tobytes() for p in M})==7920
MI = np.argsort(M,axis=1).astype(np.uint8)
irow = np.arange(len(M))[:,None]
I = np.arange(12,dtype=np.uint8)
m3 = M[irow,M[irow,M]]
is3 = np.all(m3==I,axis=1) & np.any(M!=I,axis=1)

def norm(a): return (a-a[...,0,None])%3
A = np.unique(norm(K),axis=0)
assert len(A)==243
def act(p,a): return a[...,np.argsort(p)]
def key(a): return a.tobytes()
Aidx = {key(a):i for i,a in enumerate(A)}
def cl(a): return Aidx[key(norm(a))]
local = len(A)*len(M)
assert suz%local==0 and suz//local%3
print("Suz: |3^5:M11|",local,"index",suz//local,"factorizations",
      factorint(local),factorint(suz//local),flush=True)

remaining = {key(p) for p in M[is3]}
types = [(I,1)]
while remaining:
    t = np.frombuffer(min(remaining),dtype=np.uint8)
    orb = {key(p) for p in M[irow,t[MI]]}
    assert orb <= remaining
    types.append((t,len(orb)))
    remaining -= orb

all_excluded = True
for t,psz in types:
    t2 = t[t]
    cent = M[np.all(M[:,t]==t[M],axis=1)]
    rev = M[np.all(M[:,t2]==t[M],axis=1)]
    assert len(cent)*psz==len(M)
    delta = np.unique(norm(A-act(t,A)),axis=0)
    idx = {}
    words = []
    for a in A:
        i = cl(a)
        if i in idx: continue
        j = len(words); words.append(a)
        for z in norm(delta+a): idx[cl(z)] = j
    assert len(idx)==243
    # Fuse shift cosets under the projected centralizer to give actual
    # subgroup class sizes and one invertibility certificate per class.
    seen = set()
    order3_mass = 0
    for j,a in enumerate(words):
        if j in seen: continue
        orb = {idx[cl(v)] for v in a[np.argsort(cent,axis=1)]}
        assert j in orb and not seen.intersection(orb)
        seen |= orb
        if not np.any(a) and np.array_equal(t,I): continue
        b = norm(a+act(t,a))
        cube = norm(b+act(t2,a))
        if np.any(cube): continue
        size = len(orb)*len(delta)*psz
        order3_mass += size
        hit = None
        for g in rev:
            v = norm(act(g,b))
            diff = norm(a-v)
            if idx[cl(v)]!=j: continue
            u = next(x for x in A if np.array_equal(norm(x-act(t,x)),diff))
            # (g,u) (t,a)^2 (g,u)^-1 = (t,a) in the scalar quotient.
            assert np.array_equal(g[t2],t[g])
            assert np.array_equal(norm(v+u-act(t,u)),a)
            hit = (g.tolist(), u.tolist()); break
        if hit is None: all_excluded = False
        print("Suz local: projection",t.tolist(),"shift",a.tolist(),
              "|class|",size,"conjugates square back by (perm,shift)",hit,flush=True)
    print("order-three elements over projected class size",psz,":",order3_mass,flush=True)
print("All Suz order-3 classes have two distinct conjugate powers:",all_excluded,flush=True)

# The remaining odd primes need no extrapolation from small class samples.
# Use the standard subgroup chain J2 < G2(4) < Suz for Sylow 5.
j2 = 604800
g24 = 4**6*(4**6-1)*(4**2-1)
assert g24%j2==0 and suz%g24==0 and suz//j2%5
print("J2 < G2(4) < Suz indices",g24//j2,suz//g24,
      ": all four J2 order-5 classes fuse exponents (1,4) from turn 8.")
for p in (7,11,13):
    assert suz%p==0 and suz%(p*p)!=0
    print("Suz",p,": prime-order Sylow; nontrivial power fusion by Burnside.")
print("Odd-divisor coverage extends to outer Suz:2 classes: the odd-prime-order power lies in Suz.",
      "Pure 2-power classes are not certified by this run.")
```
