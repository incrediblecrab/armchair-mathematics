```python
from itertools import combinations, permutations, product
from time import monotonic
from math import comb
import numpy as np

start = monotonic()
g = np.array(list(product(range(2), range(4), range(4), range(4))), dtype=np.int16)
mod = np.array([2,4,4,4])
enc = np.array([64,16,4,1])
idx = np.arange(128)
add = ((g[:,None,:] + g) % mod) @ enc
neg = (-g % mod) @ enc
U = [64] + [16,4,1]*3 + [85]

def count(seq):
    dp = np.zeros((len(seq)+1,128), dtype=np.int64)
    dp[0,0] = 1
    for v in seq:
        dp[1:] += dp[:-1][:,add[neg[v]]]
    return dp

du = count(U)
assert du[11,0] == 1 and not du[1:11,0].any()

# First exhaust all basis-shaped V, not just the stated h-bits and f0.
# F(b,r)=(b+beta.r, A*r+b*t); t in {0,2}^3, beta in {0,1}^3.
# T[u,F(u)] counts complementary U and F(U) choices for this residue.
T = du[1:12].T @ du[11:0:-1][:,neg]
rs = g[:64,1:]
cols = np.array(list(combinations(range(64),3)))
p = ((rs & 1) @ [4,2,1])[cols]
ok = ((p!=0).all(1) & (p[:,0]!=p[:,1]) & (p[:,0]!=p[:,2]) &
      (p[:,1]!=p[:,2]) & ((p[:,0]^p[:,1]^p[:,2])!=0))
bases = rs[cols[ok]].transpose(0,2,1)
bits = np.array(list(product(range(2),repeat=3)),dtype=np.int16)
lo, hi, nlo, zeros = 10**9, -1, 0, 0
for A in np.array_split(bases,56):
    ar = g[:,1:] @ A.transpose(0,2,1)
    for t in 2*bits:
        low = ((ar + g[:,0,None]*t) & 3) @ [16,4,1]
        for beta in bits:
            image = low + 64*((g[:,0]+g[:,1:]@beta) & 1)
            N = T[idx,image].sum(1)
            m = int(N.min())
            if m < lo:
                lo, nlo = m, 0
                bestV = image[int(N.argmin()),U].tolist()
            if m == lo:
                nlo += 6*int((N==m).sum())
            hi = max(hi,int(N.max()))
            zeros += 6*int((N==0).sum())
dp = count(U+bestV)
assert dp[12,0] == lo and dp[12].sum() == comb(22,12)
print("q=4 all ordered relative bases:",6*len(bases)*64,"N12=0:",zeros,
      "min:",lo,"multiplicity:",nlo,"max:",hi,"minimizing V:",bestV,flush=True)

# Stronger test: U stays fixed, but V can now be ANY maximal atom.
# Write V=W*(-sum(W)), |W|=10. V is an atom iff W is zero-sum-free.
# For each j-subset Y of W, its sum must avoid BOTH Sigma_{j-1}(U)
# and Sigma_{j+1}(U). The first exclusion rules out a 12-sum in UW;
# the second rules out a 10-sum in UW, i.e. a complementary 12-sum
# that uses the eleventh term of V. These conditions are sufficient too.
def mask(vals):
    return sum(1 << int(i) for i in vals)

allowed = []
for k in range(10):
    j = k+1
    bad = (du[j-1] != 0) | (du[j+1] != 0)
    bad[0] = True
    for s in idx:
        allowed.append(mask(np.flatnonzero(~bad[add[s]])))

# Code of a partial subset = 128*length + sum. Given a new term v,
# step[v] updates the code, and safe[v] restricts the NEXT term.
step, safe = [], []
for v in idx:
    row = ((128*np.arange(1,10)[:,None]) + add[v]).ravel().tolist()
    step.append(row)
    safe.append([allowed[i] for i in row])

# Only canonical next terms under coordinate permutations fixing the prefix.
images = np.array([64*g[:,0] + g[:,1:][:,order]@[16,4,1]
                   for order in permutations(range(3))])
fixed = [mask(np.flatnonzero(images[:,i] == i)) for i in idx]
canonical = []
for H in range(64):
    ok = np.ones(128,dtype=bool)
    for a in range(6):
        if H >> a & 1:
            ok &= images[a] >= idx
    canonical.append(mask(np.flatnonzero(ok)))

nodes = [0]*11
witness = None
def visit(W, subs, cand, H):
    global witness
    d = len(W)
    nodes[d] += 1
    # A zero-sum-free W has multiplicity at most 3 per element.
    if 3*cand.bit_count() < 10-d:
        return
    choices = cand & canonical[H]
    while choices:
        bit = choices & -choices
        choices ^= bit
        v = bit.bit_length()-1
        tail = cand & -bit
        if 3*tail.bit_count() < 10-d:
            break
        if d == 9:
            witness = W + (v,)
            nodes[10] += 1
            return
        safev = safe[v]
        for s in subs:
            tail &= safev[s]
            if not tail:
                break
        if 3*tail.bit_count() < 9-d:
            continue
        extra = tuple(map(step[v].__getitem__, subs))
        visit(W+(v,), extra+subs, tail, H & fixed[v])
        if witness is not None:
            return

visit((),(0,),allowed[0],63)
print("arbitrary maximal V with fixed U: witness found =",witness is not None,
      "visited prefixes by length =",nodes,flush=True)
if witness is not None:
    total = sum((g[i] for i in witness),np.zeros(4,dtype=int))
    V = list(witness) + [int((-total % mod) @ enc)]
    dv, ds = count(V), count(U+V)
    assert dv[11,0] == 1 and not dv[1:11,0].any()
    assert ds[12,0] == 0 and ds[12].sum() == comb(22,12)
    print("U coordinates:",g[U].tolist(),"V coordinates:",g[V].tolist(),
          "indexed N12:",int(ds[12,0]))
print("seconds:",round(monotonic()-start,2))
```
