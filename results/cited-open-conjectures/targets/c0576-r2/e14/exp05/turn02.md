```python
from itertools import combinations, product
from collections import Counter
import tempfile
import numpy as np

E = 255
sub = lambda f,g: f & g == f
line = sum(1 << (i-1) for i in (1,6,7,8))
lines = {line}
for i,j in combinations(range(1,8),2):
    m = sum(1 << (k-1) for k in (i,j,i^j))
    if not sub(m,line):
        lines.add(m)
for i in range(1,8):
    m = 128 | (1 << (i-1))
    if not sub(m,line):
        lines.add(m)
def primal(m):
    return m.bit_count() if m.bit_count()<2 else 2 if any(sub(m,l) for l in lines) else 3
r = [m.bit_count()-3+primal(E^m) for m in range(256)]
F = [m for m in range(256) if all(r[m|b]>r[m] for b in (1<<j for j in range(8)) if not m&b)]
T = [13,30,44,76,140]
H = [62,94,77,108,173,204]
assert set(T+H+[31,158]) == {f for f in F if sub(12,f) and r[f] in (3,4)}
grid = np.array(list(product(range(7),repeat=5)), dtype=np.int16)
# A cut is sum of the cover heights minus (k-1)z(P) minus z(B) <= 0.
cuts = []
for p in F:
    for b in F:
        if sub(p,b) and r[b]-r[p]==2:
            mid = [g for g in F if sub(p,g) and sub(g,b) and r[g]==r[p]+1]
            cuts.append((p,b,mid))
cuts.sort(key=lambda c: (c[:2]!=(30,255), c[0], c[1]))
assert set(cuts[0][2])=={31,62,94,158}

data = bytearray()
for u,v in product(range(1,4),repeat=2):
    z = {f:u*int(sub(3,f))+v*int(sub(12,f)) for f in F}
    z.update({31:5,158:5,255:8})
    for f in T+H:
        z[f]=0
    lo = np.zeros((len(grid),6),dtype=np.int16)
    top = {}
    valid = np.ones(len(grid),dtype=bool)
    for p,b,mid in cuts:
        w = Counter(mid)
        w[p] -= len(mid)-1
        w[b] -= 1
        lhs = sum(w[f]*z[f] for f in w) + sum(w[f]*grid[:,i] for i,f in enumerate(T) if w[f])
        if b in H:
            j = H.index(b)
            lo[:,j] = np.maximum(lo[:,j],lhs)
        else:
            s = tuple(i for i,f in enumerate(H) if w[f])
            if s:
                assert b==255 and all(w[H[i]]==1 for i in s)
                top[s] = np.minimum(top.get(s,100),-lhs)
            else:
                valid &= lhs<=0
    valid &= (lo<=6).all(axis=1)
    for s,cap in top.items():
        valid &= lo[:,s].sum(axis=1)<=cap
    sets=list(top)
    idx = [[k for k,s in enumerate(sets) if j in s] for j in range(6)]
    start=len(data)
    for n in np.flatnonzero(valid):
        h=lo[n].tolist()
        caps=[int(np.broadcast_to(top[s],(len(grid),))[n])-sum(h[j] for j in s) for s in sets]
        prefix=bytes([u,v]+grid[n].tolist())
        def visit(j):
            if j==6:
                data.extend(prefix)
                data.extend(h)
                return
            base=h[j]
            ks=idx[j]
            maxinc=min([6-base]+[caps[k] for k in ks])
            for inc in range(maxinc+1):
                h[j]=base+inc
                visit(j+1)
                if inc<maxinc:
                    for k in ks:
                        caps[k]-=1
            for k in ks:
                caps[k]+=maxinc
            h[j]=base
        visit(0)
    print((u,v),"rank-3 rows extendible through gap-two cuts:",int(valid.sum()),
          "complete tables:",(len(data)-start)//13)
rows = np.frombuffer(data,dtype=np.uint8).reshape(-1,13)
assert np.all(10+rows[:,7].astype(int)+rows[:,8] <= 8+3*rows[:,3].astype(int))
with tempfile.NamedTemporaryFile(dir=".",prefix="fano_line167_",suffix=".npz",delete=False) as out:
    np.savez_compressed(out,rows=rows,F=F,r=r,T=T,H=H)
    print("saved",out.name,"tables",len(rows),"gap-two intervals",len(cuts))
```
