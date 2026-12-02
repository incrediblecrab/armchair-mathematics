```python
from pathlib import Path
from functools import cache
from collections import Counter
import hashlib
import numpy as np

p = Path("/tmp/kalai12-orient-_quj18dc")
z = np.load(p/"scan.npz")
O, sizes, q, mirror, offset, types, A, rows = (
    z[k] for k in ("O","sizes","q","mirror","offset","types","A","rows"))
N = np.load(p/"meet.npy", mmap_mode="r")
m = len(q)
J = np.arange(m)
full = (1 << sizes.astype(np.int32))-1
pop = np.array([u.bit_count() for u in range(4096)], dtype=np.uint8)
star = np.array([sum(1 << i for i,x in enumerate(o) if int(x)&1) for o in O])
assert np.array_equal(pop[star],q)
B = A[types].copy()
valid = (B == pop[None,:]) & (np.arange(4096)[None,:] <= full[:,None])

L = np.empty((len(rows),m), dtype=np.uint16)
for r,(j,u,_) in enumerate(rows):
    ids = [offset[j]+i for i in range(int(sizes[j])) if (int(u)>>i)&1]
    L[r] = np.bitwise_and.reduce(N[ids],axis=0)
assert np.array_equal(B[J,L].sum(axis=1),rows[:,2])

@cache
def shifts(d,u):
    f = (1<<d)-1
    return tuple(sorted({((u<<h)|(u>>(d-h))) & f for h in range(d)}))

@cache
def reversed_offsets(d,u):
    return sum(1<<((-i)%d) for i in range(d) if (u>>i)&1)

# In any family of size >=4863, a failed seed and all its dihedral
# images are forbidden, including inside the OTHER seed searches.
active = np.ones(len(rows), dtype=bool)
death = np.zeros(len(rows),dtype=np.int16)
last = rows[:,2].copy()
iteration = 0
while active.any():
    iteration += 1
    ids = np.flatnonzero(active)
    last[ids] = B[J,L[ids]].sum(axis=1,dtype=np.int32)
    bad = ids[last[ids] < 4863]
    active[bad] = False
    death[bad] = iteration
    print("round",iteration,"full-orbit sum",int(B[J,full].sum()),
          "tested",len(ids),"eliminated",len(bad),"remaining",int(active.sum()),
          "tested min/max",int(last[ids].min()),int(last[ids].max()),flush=True)
    if not len(bad):
        break
    for j,u,_ in rows[bad]:
        j,u = int(j),int(u)
        d,h = int(sizes[j]),int(mirror[j,0])
        valid[j,list(shifts(d,u))] = False
        valid[h,list(shifts(d,reversed_offsets(d,u)))] = False
    for k in range(12):
        v = valid.reshape(m,-1,2,1<<k)
        v[:,:,1,:] &= v[:,:,0,:]
    B = np.where(valid,pop[None,:],np.uint8(0))
    for k in range(12):
        v = B.reshape(m,-1,2,1<<k)
        np.maximum(v[:,:,1,:],v[:,:,0,:],out=v[:,:,1,:])
    assert np.array_equal(B[J,star],q)

surv = np.flatnonzero(active)
assert len(surv) or int(B[J,full].sum()) == 4862
np.savez(p/"propagate.npz",B=B,valid=valid,death=death,last=last,L=L,surv=surv)
with (p/"seed-rounds.tsv").open("w") as f:
    for r,(j,u,b) in enumerate(rows):
        print(hex(int(O[j,0])),int(sizes[j]),hex(int(u)),int(b),
              int(death[r]),int(last[r]),sep="\t",file=f)
print("trace SHA256",hashlib.sha256((p/"seed-rounds.tsv").read_bytes()).hexdigest())
print("remaining",len(surv),"shapes",len(set(rows[surv,0])),
      "by seed size",dict(sorted(Counter(int(rows[r,1]).bit_count() for r in surv).items())))
print("final unconditioned sum",int(B[J,full].sum()))
for r in sorted(surv,key=lambda r:(-last[r],r))[:15]:
    j,u,_ = map(int,rows[r])
    print("live",hex(int(O[j,0])),[i for i in range(int(sizes[j])) if (u>>i)&1],int(last[r]))
for r,(j,u,_) in enumerate(rows):
    if int(O[j,0]) == 0x1ff:
        print("fan",[i for i in range(12) if (int(u)>>i)&1],
              "death round",int(death[r]),"last bound",int(last[r]))
```
