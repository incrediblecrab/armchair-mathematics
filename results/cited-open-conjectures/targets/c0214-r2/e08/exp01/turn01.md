```python
from math import comb, lcm
from fractions import Fraction
import numpy as np

def parts(mask):
    return tuple(i for i in range(mask.bit_length(), 0, -1) if mask & (1 << (i-1)))

def mask(p):
    return sum(1 << (i-1) for i in p)

def tail(s):
    return s ^ (1 << (s.bit_length()-1)) if s else 0

def conjugate(a, b):
    # Z_{j+1} = [[I,T_j],[0,I]] diag(Z_j,Z_j).
    # All updates use disjoint source/destination halves.
    n = 1 << b
    bound = max(abs(int(a.min())), abs(int(a.max())))
    for j in range(b):
        m = 1 << j
        bound *= j + 2  # at most j+1 preimages under tail, plus the old entry
        assert bound < 2**63
        v = a.reshape(n, -1, 2*m)
        v[:, :, m] -= v[:, :, 0]
        for r in range(j):
            h = 1 << r
            v[:, :, m:m+h] -= v[:, :, h:2*h]
    bound = max(abs(int(a.min())), abs(int(a.max())))
    assert n * bound < 2**63
    for j in range(b):
        m = 1 << j
        v = a.reshape(-1, 2*m, n)
        v[:, 0, :] += v[:, m, :]
        for r in range(j):
            h = 1 << r
            v[:, h:2*h, :] += v[:, m:m+h, :]

def contained(p, q):
    return len(p) <= len(q) and all(x <= y for x, y in zip(p, q))

# Check the fast conjugation against the defining containment matrix.
p4 = [parts(i) for i in range(16)]
z4 = np.array([[contained(p, q) for q in p4] for p in p4], dtype=np.int64)
a4 = (np.arange(256, dtype=np.int64).reshape(16, 16)**2 % 37) - 18
v4 = a4.copy()
conjugate(v4, 4)
assert np.array_equal(v4 @ z4, z4 @ a4)

b, d = 11, 22
n, m = 1 << b, 1 << (b-1)
idx = np.arange(n)
tails = np.array([tail(s) for s in range(n)])
rows = np.array([parts(s) + (0,)*(b+1-len(parts(s))) for s in range(n)], dtype=np.int8)

# Column beta starts with 11; lambda=(12+L,beta).
admissible = np.ones((n,m), dtype=bool)
connected = admissible.copy()
for i in range(b):
    lower = rows[m:,i][None,:]
    inner_lower = rows[:,i+1,None]
    admissible &= inner_lower <= lower
    connected &= (inner_lower >= lower) | (rows[:,i,None] <= lower)
connected &= admissible

den = lcm(*(comb(d,k) for k in range(d+1)))
hnum = np.zeros((n,m), dtype=np.int64)
leading = np.zeros_like(hnum)
support = np.zeros_like(admissible)
w = np.zeros((n,n), dtype=np.int64)
samples = [((), tuple(range(11,0,-1))), ((10,7,5,2), (11,8,6,3))]
vectors = [[] for _ in samples]
counts = {key: [0,0,0] for key in ("whole", "new", "admissible")}
negative_examples = []
min_bern = None
print("admissible, connected, disconnected:", int(admissible.sum()),
      int(connected.sum()), int((admissible & ~connected).sum()), flush=True)

for k in range(d+2):
    conjugate(w, b)
    c = comb(d+1,k)
    assert max(abs(int(w.min())), abs(int(w.max()))) + c < 2**63
    np.negative(w, out=w)
    w[idx, tails] += c
    if k == d+1:
        print("W23 nonzeros, min, max:", np.count_nonzero(w), int(w.min()), int(w.max()))
        break
    core = w[:,m:]
    new = core[:m,:]
    for key, block in (("whole", w), ("new", new), ("admissible", core[admissible])):
        neg, pos = int(np.count_nonzero(block < 0)), int(np.count_nonzero(block > 0))
        for i, t in enumerate((neg, block.size-neg-pos, pos)):
            counts[key][i] += t
    if np.any(w < 0):
        i,j = map(int, np.unravel_index(w.argmin(), w.shape))
        negative_examples.append((k,parts(i),parts(j),int(w[i,j])))
    positive = new[new > 0]
    if positive.size:
        val = int(positive.min())
        ratio = Fraction(val, comb(d,k))
        if min_bern is None or ratio < min_bern[0]:
            i,j = map(int, np.argwhere(new == val)[0])
            min_bern = ratio, k, parts(i), parts(j+m), val
    support |= core != 0
    weight = den // comb(d,k)
    mx = max(abs(int(core.min())), abs(int(core.max())))
    assert mx*weight + max(abs(int(hnum.min())), abs(int(hnum.max()))) < 2**63
    assert mx + max(abs(int(leading.min())), abs(int(leading.max()))) < 2**63
    hnum += weight*core
    leading += (-1)**(d-k)*core
    for vec,(mu,beta) in zip(vectors,samples):
        vec.append(int(w[mask(mu),mask(beta)]))

print("counts (negative, zero, positive):", counts)
print("negative examples (k,mu,beta,W):", negative_examples)
print("least positive normalized Bernstein coefficient in new block:", min_bern)
print("nonzero Q outside admissible; admissible support vs connected mismatches:",
      np.count_nonzero(support & ~admissible), np.count_nonzero((support ^ connected) & admissible))
print("nonzero [x^22] entries in new block:", np.count_nonzero(leading[:m]))
small = int(hnum[connected].min())
i,j = map(int,np.argwhere(connected & (hnum == small))[0])
print("minimum connected H(0), mu, beta, multiplicity:",
      Fraction(small,(d+1)*den),parts(i),parts(j+m),np.count_nonzero(connected & (hnum == small)))
for s,vec in zip(samples,vectors):
    print("mu,beta:",s,"W0..22:",vec)

# Independent strict-chain count directly on shifted cells of the second sample.
mu,beta = samples[1]
L = 3
lam = (b+1+L,) + beta
cells = [(i,j) for i,a in enumerate(lam)
         for j in range(i+(mu[i] if i<len(mu) else 0), i+a)]
cellid = {cell:h for h,cell in enumerate(cells)}
pred = [sum(1 << cellid[p] for p in ((i-1,j),(i,j-1)) if p in cellid) for i,j in cells]
ideals = [0]
for h,req in enumerate(pred):
    ideals += [s | (1 << h) for s in ideals if (s & req) == req]
ids = {s:i for i,s in enumerate(ideals)}
edges = [[(i,ids[s | (1<<h)]) for i,s in enumerate(ideals)
          if not (s & (1<<h)) and (s & req) == req] for h,req in enumerate(pred)]
f = [int(s == 0) for s in ideals]
top = ids[(1 << len(cells))-1]
chains = []
for k in range(1,len(cells)+1):
    g = f.copy()
    for layer in edges:
        for i,j in layer:
            g[j] += g[i]
    f = [y-x for x,y in zip(f,g)]
    chains.append(f[top])
chain_H = sum(Fraction((-1)**(k-1)*v,k) for k,v in enumerate(chains,1))
bernstein_H = sum(Fraction(v,(d+L+1)*comb(d+L,k)) for k,v in enumerate(vectors[1]))
assert chain_H == bernstein_H
print("independent check: lambda, mu, ideals, C_1..C_d, H:",
      lam,mu,len(ideals),chains,chain_H)
```
