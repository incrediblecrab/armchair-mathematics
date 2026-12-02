```python
import itertools
from collections import Counter
import numpy as np

def tup(v):
    return tuple(map(int, v))

# Euclidean coordinates, with coroot lattice D4. B stores twice each positive root.
B = []
for i in range(4):
    b = [0]*4
    b[i] = 2
    B.append(b)
    for j in range(i+1, 4):
        for s in (-2, 2):
            c = b.copy()
            c[j] = s
            B.append(c)
B.extend((1, *s) for s in itertools.product((-1, 1), repeat=3))
B = np.array(B, dtype=np.int64)
C = 4*B // (B*B).sum(axis=1)[:, None]
assert len(B) == 24 and np.array_equal(C*(B*B).sum(axis=1)[:, None], 4*B)

def act(i, p):
    x,y,z,t = p
    if i == 0: return (1-y,1-x,z,t)
    if i == 1: return (x,z,y,t)
    if i == 2: return (x,y,t,z)
    if i == 3: return (x,y,z,-t)
    assert (x-y-z-t) % 2 == 0
    h = (x-y-z-t)//2
    return (x-h,y+h,z+h,t+h)

def length(p):
    n = (B @ p)//2
    return int(np.abs(n).sum() + (n <= 0).sum())

rho = (8,3,2,1)
orbit = [rho]
seen = {rho}
for p in orbit:
    for s in range(1,5):
        q = act(s,p)
        if q not in seen:
            orbit.append(q)
            seen.add(q)
U = np.array(orbit)
powers = 1 << np.arange(24, dtype=np.int64)
signs = ((U @ B.T < 0) @ powers).tolist()
chamber = {m:i for i,m in enumerate(signs)}
uid = {p:i for i,p in enumerate(orbit)}
assert len(chamber) == len(U) == 1152 and not np.any(U @ B.T == 0)
refl = np.array([[uid[tup(q)] for q in U - ((U @ b)//2)[:,None]*c]
                 for b,c in zip(B,C)])
simple_wall = {(2,2,0,0):1, (0,2,-2,0):0, (0,0,2,-2):0,
               (0,0,0,2):0, (1,-1,-1,-1):0}

def scan(a,b,v):
    p = tuple(-i for i in (2*a+3*b,a+b,a+b,b))
    for s in reversed(v):
        p = act(s,p)
    top = p
    L = length(p)
    word = []
    while p != (0,0,0,0):
        l = length(p)
        s,p = next((s,q) for s in range(5) if length(q := act(s,p)) == l-1)
        word.append(s)
    assert len(word) + 24 == L
    # Appending the longest finite word makes the maximal lift and does not
    # change the projected subword set: every finite suffix fixes the origin.
    pts = {p}
    for s in reversed(word):
        pts |= {act(s,q) for q in pts}
    P = np.array(sorted(pts))
    N = len(P)
    ti = int(np.flatnonzero(np.all(P == top,axis=1))[0])
    assert not np.any((P @ B.T) % 2)
    n = (P @ B.T)//2
    ell = np.abs(n).sum(axis=1) + (n <= 0).sum(axis=1)
    u = np.array([chamber[m] for m in ((n <= 0) @ powers).tolist()])
    deg = np.full(N,24)
    down = deg.copy()
    lines = []
    for h,c in enumerate(C):
        f = 2*P - n[:,h,None]*c
        ids = np.lexsort((ell,f[:,3],f[:,2],f[:,1],f[:,0]))
        cut = np.any(np.diff(f[ids],axis=0) != 0,axis=1)
        starts = np.r_[0,np.flatnonzero(cut)+1,N]
        sizes = np.diff(starts)
        group = np.repeat(np.arange(len(sizes)),sizes)
        assert np.all(np.diff(ell[ids])[~cut] > 0)
        assert np.all(np.diff(n[ids,h])[~cut] % 2 == 0)
        deg[ids] += np.repeat(sizes-1,sizes)
        down[ids] += np.arange(N) - np.repeat(starts[:-1],sizes)
        lines.append((ids,group,int(max(sizes))))
    assert np.array_equal(down,ell) and deg.min() == deg[ti] == L

    pos = deg > L
    raw = np.zeros(N,dtype=int)
    det = raw.copy()
    detcov = raw.copy()
    detsimple = raw.copy()
    covers = [[] for _ in range(N)]
    for h,(ids,g,m) in enumerate(lines):
        for k in range(1,m):
            same = g[:-k] == g[k:]
            lo,hi = ids[:-k][same],ids[k:][same]
            cv = ell[hi] == ell[lo]+1
            # Compute quotient covers before testing finite-part equality.
            for i,j in zip(lo[cv].tolist(),hi[cv].tolist()):
                covers[i].append(j)
            keep = refl[h,u[lo]] == u[hi]
            raw[lo] += pos[hi]
            det[lo] += keep & pos[hi]
            detcov[lo] += keep & pos[hi] & cv
            wall = simple_wall.get(tup(B[h]))
            if wall is not None:
                detsimple[lo] += keep & pos[hi] & (n[lo,h]+n[hi,h] == 2*wall)
    assert all(covers[i] or i == ti for i in range(N))
    witness = np.where(pos,np.arange(N),-1)
    nxt = np.full(N,-1)
    for i in np.argsort(-ell):
        if witness[i] < 0:
            for j in covers[i]:
                if witness[j] >= 0:
                    nxt[i],witness[i] = j,witness[j]
                    break
    eligible = np.flatnonzero((~pos) & (witness >= 0))
    assert np.all((raw == 0) | (witness >= 0))
    print("CASE",a,b,v,"top",top,"u_top*rho",tup(U[u[ti]]),
          "L",L,"points",N,"zero",int((~pos).sum()),"eligible",len(eligible),
          "fail",int((det[eligible]==0).sum()),
          "noDetectingCover",int((detcov[eligible]==0).sum()),
          "noSimpleDetector",int((detsimple[eligible]==0).sum()),
          "positiveMoves(raw,kept)",(int(raw[eligible].sum()),int(det[eligible].sum())),
          "detectorHistogram",dict(sorted(Counter(det[eligible].tolist()).items())),
          flush=True)
    if not len(eligible):
        return
    i = min(eligible,key=lambda j:(det[j]!=0,detcov[j]!=0,det[j],
                                  detsimple[j],-raw[j],j))
    def vertex(j):
        return (tup(P[j]),tup(U[u[j]]),int(ell[j]),int(deg[j]))
    path = [vertex(i)]
    j = i
    while nxt[j] >= 0:
        j = nxt[j]
        path.append(vertex(j))
    print("x -> witness via quotient covers (p,u*rho,length,degree)",path)
    neighbors = []
    for h,(ids,g,_) in enumerate(lines):
        r = np.flatnonzero(ids == i)[0]
        for j in ids[g == g[r]]:
            if ell[j] > ell[i] and refl[h,u[i]] == u[j]:
                neighbors.append((tup(B[h]),int(n[i,h]+n[j,h])//2,vertex(j)))
    print("all upward maximal neighbors (2*beta,wallLevel,vertex)",neighbors,flush=True)

for a,b in ((1,1),(2,1),(1,2)):
    for v in ((2,3),(3,2)):
        scan(a,b,v)
```
