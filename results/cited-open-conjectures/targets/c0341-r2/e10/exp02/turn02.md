```python
from itertools import combinations, product
from collections import Counter
import numpy as np

def edge(u,v):
    return min(u,v), max(u,v)

B = list(combinations(range(4),2))
I = [(0,4),(1,4),(2,4),(0,5),(2,5),(3,5),(4,5)]
E = B+I
F = [(0,1,4),(1,2,4),(2,3,5),(3,0,5),(0,4,5),(2,4,5)]
# Left boundary = (rim1,u,rim4,v), interiors = (z,rim0).
# Right boundary rotates left by one, interiors = (rim3,rim2).
rot = (1,2,3,0)
perm = [B.index(edge(rot[u],rot[v])) for u,v in B]
D = np.array(list(product((1,2,3),repeat=7)),dtype=np.int8)
fi = [[E.index(edge(f[i],f[j])) for i,j in B[:0]+[(0,1),(0,2),(1,2)]] for f in F]

def odd_table(h):
    T = np.empty((3,)*h,dtype=bool)
    for ds in product(range(3),repeat=h):
        a,b = 0,100
        for d in ds:
            p = 2*(d+1)
            a,b = min(a+p,b+7-p), min(b+p,a+7-p)
        T[ds] = b >= 7
    return T
tables = {}
cycles = []
for h in range(3,7):
    for S in combinations(range(6),h):
        adj = {v:[w for w in S if edge(v,w) in E] for v in S}
        if any(len(x)!=2 for x in adj.values()):
            continue
        p = [S[0],adj[S[0]][0]]
        while True:
            w = next(w for w in adj[p[-1]] if w!=p[-2])
            if w==p[0]:
                break
            p.append(w)
        if len(p)==h:
            if h not in tables:
                tables[h] = odd_table(h)
            cycles.append(([E.index(edge(p[i-1],p[i])) for i in range(h)],tables[h]))

C = [sum(1<<j for j in c) for c in combinations(range(5),2)]
def sig(t):
    return tuple(sorted(sum(((x>>i)&1)<<j for j,x in enumerate(t)) for i in range(5)))
reps = {}
for t in product(C,repeat=4):
    reps.setdefault(sig(t),t)
R = list(reps.values())
ri = {sig(t):i for i,t in enumerate(R)}
rr = [ri[sig(tuple(t[j] for j in rot))] for t in R]
Q = len(R)
X = np.empty((Q,100,6),dtype=np.uint8)
X[:,:,:4] = np.array(R)[:,None,:]
X[:,:,4:] = list(product(C,repeat=2))
pop = np.array([i.bit_count() for i in range(32)],dtype=np.int8)
J = [2-pop[X[:,:,u]&X[:,:,v]] for u,v in E]

def pack(A):
    return np.ascontiguousarray(np.pad(np.packbits(A,axis=1,bitorder="little"),
                                       ((0,0),(0,3)))).view("<u8")
base = np.full((len(D),Q,2),np.iinfo(np.uint64).max,dtype="<u8")
for e in range(7):
    j = J[6+e]
    K = np.stack([pack((j>=d-1)&(j<=d)) for d in (1,2,3)])
    base &= K[D[:,e]-1]
allow = []
for f,ix in zip(F,fi):
    j = np.stack([J[i] for i in ix])
    meet = X[:,:,f[0]] & X[:,:,f[1]] & X[:,:,f[2]]
    same = np.all(j==1,axis=0)
    forbidden = [np.zeros_like(same),same&(meet!=0),same&(meet==0)]
    forbidden += [(j[i]==1)&(j[(i+1)%3]==2)&(j[(i+2)%3]==2) for i in range(3)]
    allow.append(np.stack([pack(~v) for v in forbidden]))

modes = [(),(0,),(4,),(0,1),tuple(range(6))]
db = {}
for b in product((1,2,3),repeat=6):
    vals = list(b)+list(D.T)
    valid = np.ones(len(D),dtype=bool)
    for ix,T in cycles:
        valid &= T[tuple(vals[i]-1 for i in ix)]
        if not valid.any():
            break
    ids = np.flatnonzero(valid)
    if not len(ids):
        continue
    qs = np.flatnonzero(np.logical_and.reduce([(J[i][:,0]>=d-1)&(J[i][:,0]<=d)
                                               for i,d in enumerate(b)]))
    assert len(qs)>0
    start = base[ids[:,None],qs[None,:]]
    types = []
    for ix in fi:
        v = np.stack(np.broadcast_arrays(*(vals[i] for i in ix)))
        is111 = (v==1).sum(axis=0)==3
        is122 = ((v==1).sum(axis=0)==1)&((v==2).sum(axis=0)==2)
        types.append((np.where(is111,1,np.where(is122,2,0)),
                      np.where(is122,3+np.argmin(v,axis=0),0)))
    data = {}
    for mode in modes:
        idx = ids
        alt = np.zeros(len(idx),dtype=np.uint8)
        A = start
        for f in mode:
            typ,other = types[f]
            switch = np.flatnonzero(other[idx])
            K = allow[f][:,qs,:]
            A = np.concatenate((A & K[typ[idx]],
                                A[switch] & K[other[idx[switch]]]),axis=0)
            alt = np.concatenate((alt,alt[switch]|(1<<f)))
            idx = np.concatenate((idx,idx[switch]))
        rows = np.packbits(np.any(A!=0,axis=2),axis=1,bitorder="little")
        seen = {}
        for row,i,a in zip(rows,idx,alt):
            m = int.from_bytes(row.tobytes(),"little")
            if m not in seen:
                seen[m] = (int(i),int(a))
        minimal = []
        for m in sorted(seen,key=int.bit_count):
            if not any((p&m)==p for p in minimal):
                minimal.append(m)
        data[mode] = (len(idx),{m:seen[m] for m in minimal})
    db[b] = (qs,data)
print("boundary metrics",len(db),"quadruple orbits",Q,
      "chordless cycle filter",dict(Counter(len(ix) for ix,_ in cycles)))
print("patch rows per mode",[(m,sum(v[1][m][0] for v in db.values())) for m in modes],
      flush=True)

def sweep(lmode,rmode):
    total = checks = 0
    least = 10000
    for b,(ql,dl) in db.items():
        br = tuple(b[i] for i in perm)
        qr,dr = db[br]
        p = {int(r):i for i,r in enumerate(qr)}
        trans = [p[rr[r]] for r in ql]
        nl,L = dl[lmode]
        nr,V = dr[rmode]
        total += nl*nr
        for v,(j,c) in V.items():
            w = sum(((v>>s)&1)<<i for i,s in enumerate(trans))
            for u,(i,a) in L.items():
                checks += 1
                n = (w&u).bit_count()
                least = min(least,n)
                if n==0:
                    print("MISMATCH modes",lmode,rmode,"boundary",b,"rotated",br,
                          "internal labels L/R",D[i].tolist(),D[j].tolist(),
                          "alternate-face bitmaps L/R",a,c,flush=True)
                    return False
    print("modes",lmode,rmode,"ordered tightened patch/mask pairs",total,
          "minimal-mask comparisons",checks,"least common boundary orbits",least,flush=True)
    return True
for l,r in [(1,0),(2,0),(3,0),(3,3),(4,4)]:
    if not sweep(modes[l],modes[r]):
        break
```
