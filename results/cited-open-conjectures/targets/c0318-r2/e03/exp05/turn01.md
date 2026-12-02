```python
from functools import cache
from pathlib import Path
from tempfile import mkdtemp
import numpy as np

work = Path(mkdtemp(prefix="tri13_bundles_"))
print("data directory:", work, flush=True)
n = 13
ch = [(i,j) for i in range(n) for j in range(i+2,n) if (i,j)!=(0,n-1)]
cb = {p:1<<k for k,p in enumerate(ch)}
ear = [cb[tuple(sorted(((i-1)%n,(i+1)%n)))] for i in range(n)]

@cache
def triang(i,j):
    if j-i <= 1:
        return (0,)
    return tuple(a|b|cb.get((i,k),0)|cb.get((k,j),0)
                 for k in range(i+1,j) for a in triang(i,k) for b in triang(k,j))

def earmask(t):
    return sum(1<<i for i,b in enumerate(ear) if t&b)

T = sorted(triang(0,n-1), key=earmask)
L = len(T)
assert L == len(set(T)) == 58786 and all(t.bit_count()==10 for t in T)
E = np.array([earmask(t) for t in T], dtype=np.uint16)
nb = (L+7)//8
def asint(v):
    return int.from_bytes(np.packbits(v,bitorder="little").tobytes(),"little")
def bits(x):
    return np.unpackbits(np.frombuffer(x.to_bytes(nb,"little"),dtype=np.uint8),
                         bitorder="little",count=L)
inc = [asint(np.fromiter((bool(t&(1<<k)) for t in T),np.uint8,L))
       for k in range(len(ch))]
ds = (3,4,5,6)
q = [cb[0,d] for d in ds]
full = (1<<L)-1
common = [{} for d in ds]
for t,e in zip(T,E.tolist()):
    u = t
    met = 0
    while u:
        b = u & -u
        met |= inc[b.bit_length()-1]
        u ^= b
    for j,b in enumerate(q):
        if not t&b:
            common[j][e] = common[j].get(e,full) & met

for j,d in enumerate(ds):
    si = np.fromiter((bool(t&q[j]) for t in T),bool,L)
    oi = ~si
    m, start, w = np.unique(E[oi],return_index=True,return_counts=True)
    A = np.stack([bits(common[j][int(e)]) for e in m])
    # O[i,k]: every member of outsider bundle i meets every member of k.
    # S[i,k]: every member of outsider bundle i meets individual star member k.
    O = np.minimum.reduceat(A[:,oi],start,axis=1).astype(bool)
    S = A[:,si].astype(bool)
    assert np.array_equal(O,O.T) and np.all(O.diagonal())
    se = E[si]
    sig = np.column_stack((np.packbits(S.T,axis=1,bitorder="little"),
                           (se&255).astype(np.uint8),(se>>8).astype(np.uint8)))
    _, rep, h = np.unique(sig,axis=0,return_index=True,return_counts=True)
    P = S[:,rep].T.copy()
    pm = se[rep]
    np.savez_compressed(work/f"d{d}.npz",m=m,w=w,O=O,P=P,pm=pm,h=h)
    rescued = O & ((m[:,None]&m[None,:])==0)
    sr = P & ((pm[:,None]&m[None,:])==0)

    def evaluate(sel):
        assert np.all(O[np.ix_(sel,sel)])
        left = np.all(S[sel],axis=0)
        x, kept = int(w[sel].sum()), int(left.sum())
        if x+kept>16796:
            print("HIT d, outsider ear-center masks, |X|, distinct neighbors, size:",
                  d,m[sel].tolist(),x,int(si.sum())-kept,x+kept,flush=True)
        return x, int(si.sum())-kept, x+kept

    ears = [evaluate(np.flatnonzero(m & (1<<i))) for i in range(n)]
    single = [evaluate(np.array([i])) for i in range(len(m))]
    print("d",d,"Q",int(si.sum()),"outsiders",int(w.sum()),"bundles",len(m),
          "Q profiles",len(h),"rescued outsider-bundle pairs",int(rescued.sum()//2),
          "rescued (bundle,individual Q member) pairs",int(h@sr.sum(axis=1)),
          "best singleton completion",max(r[2] for r in single),
          "ear-seeded completion sizes",sorted(set(r[2] for r in ears)),
          "ear with center 1 (|X|,|N|,size)",ears[1],flush=True)
```
