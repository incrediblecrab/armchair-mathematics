```python
from pathlib import Path
from itertools import permutations, combinations

work = Path("/tmp/k4sites_6ululrf1")
exec((work/"sites.py").read_text())
seeds = np.load(work/"seeds.npy")
saved = np.load(work/"core.npz")
U = set(map(tuple, np.argwhere(saved["core"]).tolist()))
P = list(permutations(range(4)))
R = rev.tolist()

# Split the common table into types modulo BOTH colour and port order.
def typekey(s):
    def normal(p):
        seen = {}
        return tuple(seen.setdefault(x,len(seen)) for i in p for x in pairs[s[i]])
    return min(map(normal,P))

classes = {}
for s in U:
    classes.setdefault(typekey(s),set()).add(s)
K = sorted(classes)
print("common types (canonical inside/outside pairs, labelled rows):",
      [(''.join(map(str,k)),len(classes[k])) for k in K])

# Independent scalar join. Keep both exposed ends throughout; do not use
# representatives, matrix multiplication, or the earlier half/product code.
def join4(T):
    buckets = [[] for _ in pairs]
    for ab,ac,ad,ae in T:
        buckets[ab].append((ac,ad,ae))
    H = {}
    for ab,ac,ad,ae in T:
        for bc,bd,be in buckets[R[ab]]:
            cross = (ac,ad,bc,bd)
            H[cross] = H.get(cross,0) | 1 << (12*ae+be)
    out = [0]*144
    for (ac,ad,bc,bd),leftmask in H.items():
        rightmask = H.get((R[ac],R[bc],R[ad],R[bd]),0)
        if not rightmask: continue
        while leftmask:
            b = leftmask & -leftmask
            out[b.bit_length()-1] |= rightmask
            leftmask -= b
    return out

assert all(len({tuple(s[i] for i in p) for s in U} ^ U)==0 for p in P)
assert all(all(t[s] for s in U) for t in seeds)
def full(out):
    return all(m == (1<<144)-1 for m in out)
allout = join4(U)
print("independent unrestricted K4 projection:",
      sum(x.bit_count() for x in allout), "of", 12**4)
assert full(allout)

# Find a short port-symmetric subcertificate of exactly the same inclusion.
def test(ks):
    T = set.union(*(classes[k] for k in ks))
    return full(join4(T))
short = None
for n in (1,2,3):
    for ks in combinations(K,n):
        if test(ks):
            short = list(ks)
            break
    if short is not None: break
if short is None:
    short = K.copy()
    for k in sorted(K,key=lambda q:-len(classes[q])):
        trial = [q for q in short if q!=k]
        if trial and test(trial): short = trial
T = set.union(*(classes[k] for k in short))
print("sufficient types:", [''.join(map(str,k)) for k in short],
      "labelled input rows:", len(T),
      "labelled output rows:",sum(m.bit_count() for m in join4(T)))
```

