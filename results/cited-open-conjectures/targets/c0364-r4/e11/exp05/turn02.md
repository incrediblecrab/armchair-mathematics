```python
import itertools as it
import tempfile
from pathlib import Path
import numpy as np

work = Path(tempfile.mkdtemp(prefix="ktt_rank8_"))
print("work", str(work), flush=True)

# Generate all positive Schubert triples recursively by Horn and saturation.
horn = {1: []}
for n in range(2, 9):
    horn[n] = []
    for r in range(1, n):
        subs = list(it.combinations(range(n), r))
        tau = np.array([[s[j]-j for j in reversed(range(r))] for s in subs],
                       dtype=np.int16)
        sz = tau.sum(1)
        a,b,c = np.where(sz[:, None, None] + sz[None, :, None] == sz[None, None, :])
        vals = {S: tau[:, S].sum(1) for S in {S for tr in horn[r] for S in tr}}
        for I,J,K in horn[r]:
            ok = vals[I][a] + vals[J][b] >= vals[K][c]
            a,b,c = a[ok], b[ok], c[ok]
        horn[n].extend((subs[i],subs[j],subs[k]) for i,j,k in zip(a,b,c))
print("Horn triples by rank", [len(horn[n]) for n in range(1,9)], flush=True)

A = (2,4,6)
B = [(2,5),(3,5),(3,6)]
def normals(P,Q):
    h = np.array(A+P+Q, dtype=np.int16)
    raw = set()
    for I,J,K in horn[8]:
        R = tuple(7-i for i in K)
        v = [sum(i<t for i in S) for S,T in ((I,A),(J,P),(R,Q)) for t in T]
        row = 8*np.array(v,dtype=np.int16) - len(I)*h
        g = int(np.gcd.reduce(abs(row)))
        assert g
        raw.add(tuple(map(int,row//g)))
    keep = []
    for row in sorted(raw,key=lambda v:(sum(v),v)):
        if not any(all(a<=b for a,b in zip(u,row)) for u in keep):
            keep.append(row)
    return h,np.array(keep,dtype=np.int16)

shape = (8,)*7
grid = np.indices(shape,dtype=np.int16).reshape(7,-1).T.copy()
def mask(h,rows,shift):
    ids = np.flatnonzero(((grid@h + shift*int(h.sum()))%8)==0)
    x = grid[ids]+shift
    for j in range(0,len(rows),16):
        ok = (x@rows[j:j+16].T >= shift).all(1)
        ids,x = ids[ok],x[ok]
    out = np.zeros(shape,dtype=bool)
    out.ravel()[ids] = True
    return out

# beta/gamma exchange and simultaneous duality cover the other five orders.
for p,q in [(0,0),(0,1),(0,2),(1,1)]:
    h,rows = normals(B[p],B[q])
    weak,strict = mask(h,rows,0),mask(h,rows,1)
    ids = np.flatnonzero(weak.ravel())
    ids = ids[np.argsort(grid[ids].sum(1),kind="stable")]
    todo,mins = weak.copy(),strict.copy()
    todo.flat[0] = False
    gens = []
    for i in ids:
        if not todo.flat[i]:
            continue
        g = grid[i]
        dst = tuple(slice(int(t),8) for t in g)
        src = tuple(slice(0,8-int(t)) for t in g)
        todo[dst] &= ~weak[src]
        mins[dst] &= ~strict[src]
        gens.append(g.copy())
    assert not todo.any()
    m = grid[mins.ravel()]+1
    x = grid[strict.ravel()]+1
    spreads = np.column_stack((x[:,:3].sum(1),x[:,3:5].sum(1),x[:,5:].sum(1)))
    survive = (spreads.min(1)>=3) & (spreads.max(1)>=6)
    np.savez_compressed(work/f"case{p}{q}.npz",heights=h,rows=rows,
                        generators=np.array(gens),minimal=m)
    print("case",p,q,"Horn rows",len(rows),"weak incl zero",len(ids),
          "weak indecomposables",len(gens),"strict",len(x),
          "strict beyond spread exclusions",int(survive.sum()),
          "minimal strict",len(m),"first five",m[:5].tolist(),flush=True)
```
