```python
import itertools as it
from collections import Counter
import numpy as np

f = np.load("pentacylinder_k3_pieces_v1.npz")
rows = [tuple(map(int, row)) for row in f["bands"]]
orbits = {tuple(map(int, row)) for row in f["orbits"]}
reps = f["reps"]
laws = [tuple(map(int, row)) for row in f["laws"]]
R = (4,3,4,4,3)
assert f["capOK"].all()
h = len(laws)
ALL = (1 << h)-1
perms = list(it.permutations(range(7)))
lut = np.array([[sum(1 << q[c] for c in range(7) if v >> c & 1)
                 for v in range(128)] for q in perms], dtype=np.uint8)
pop = np.array([v.bit_count() for v in range(128)], dtype=np.int8)
L = [j for j in range(5) for t in (0,1)]
U = [(j+t)%5 for j in range(5) for t in (0,1)]
relation = np.zeros((len(rows), h), dtype=np.uint16)

# Give each actual coloring of the far ring a bit. A band has an extension
# precisely when the ten edge-acceptance bitsets have nonempty intersection.
def half_tests(patterns, bits):
    out = []
    for x in patterns:
        z = bits[0][x[0]]
        for k in range(1,5):
            z &= bits[k][x[k]]
        out.append(z)
    return out

for s in range(5):
    B = R[s:]+R[:s]
    ids = [i for i,row in enumerate(rows) if row[:5]==B]
    X = [rows[i][5:] for i in ids]
    pre = sorted({x[:5] for x in X})
    suf = sorted({x[5:] for x in X})
    D = {x:i for i,x in enumerate(pre)}
    E = {x:i for i,x in enumerate(suf)}
    ix = [(D[x[:5]],E[x[5:]]) for x in X]
    out = np.zeros((len(X),h), dtype=np.uint16)
    for j in range(h):
        outer = np.unique(lut[:,np.roll(reps[j], -s)], axis=0)
        for i in range(h):
            overlap = pop[reps[i,L] & outer[:,U]]
            bits = [[0]+[int.from_bytes(np.packbits(
                         (overlap[:,e]>=3-p) & (overlap[:,e]<=4-p),
                         bitorder="little"),"little") for p in (1,2,3,4)]
                    for e in range(10)]
            a = half_tests(pre,bits[:5])
            b = half_tests(suf,bits[5:])
            hits = np.fromiter((bool(a[u]&b[v]) for u,v in ix),
                               dtype=np.uint16,count=len(ix))
            out[:,i] |= hits << j
    relation[ids] = out
    print("phase",B,"relations",len(set(map(tuple,out))),flush=True)

supports = [sum(1<<i for i,z in enumerate(rr) if z) for rr in relation]
cnt = Counter(supports)
print("admitted near-law counts (labeled bands):",
      sorted(Counter(m.bit_count() for m in supports).items()))
print("admitted near-law counts (band orbits):",
      sorted(Counter(m.bit_count() for row,m in zip(rows,supports) if row in orbits).items()))
print("near-to-far pair counts:",
      sorted(Counter(sum(int(x).bit_count() for x in r) for r in relation).items()))
always = [i for i in range(h) if all(m>>i&1 for m in cnt)]
print("near laws admitted by every band:",[(i,laws[i]) for i in always])
common_sizes = Counter()
for m,n in cnt.items():
    for q,t in cnt.items():
        common_sizes[(m&q).bit_count()] += n*t
print("common middle-law counts (ordered labeled band pairs):",sorted(common_sizes.items()))
print("assemblies with fixed middle rim and independent end caps:",
      len(f["caps"])**2*len(rows)**2,
      "without integer gluing:",len(f["caps"])**2*common_sizes[0])
minimum = min(common_sizes)
m,q = next((m,q) for m in sorted(cnt) for q in sorted(cnt) if (m&q).bit_count()==minimum)
ia,ib = supports.index(m),supports.index(q)
print("minimum intersection witness; each row is far rim then interleaved cross labels:")
print(rows[ia],rows[ib],"middle indices",[i for i in range(h) if (m&q)>>i&1])
np.savez_compressed("pentacylinder_k3_relations_v1.npz",relation=relation,
                    supports=np.array(supports,dtype=np.uint16),witness=[ia,ib])
```
