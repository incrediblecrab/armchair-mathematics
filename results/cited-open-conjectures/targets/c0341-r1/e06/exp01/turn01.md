```python
import itertools as it
import os
import tempfile
import time
from collections import Counter
import numpy as np

start = time.monotonic()
work = tempfile.mkdtemp(prefix="oct_tree_", dir=".")
print("workspace", work, flush=True)

# Vertices 2i and 2i+1 are opposite. Face bit i selects its axis-i vertex.
V = range(6)
edges = [(a,b) for a,b in it.combinations(V,2) if a//2 != b//2]
ei = {e:i for i,e in enumerate(edges)}
def edge(a,b):
    return ei[tuple(sorted((a,b)))]
pairs = [(0,1),(0,2),(1,2)]
faces = [tuple(2*i+((f>>i)&1) for i in range(3)) for f in range(8)]
face_edges = [[edge(v[i],v[j]) for i,j in pairs] for v in faces]
perms = list(it.permutations(range(3)))

# A short odd cycle either projects to a simple core cycle or uses the
# complementary paths of just one edge (length 9). On a simple core cycle,
# parity is changed most cheaply by switching one shortest-path choice.
cycles = []
ok = {}
for n in range(3,7):
    q = np.arange(4**n, dtype=np.int32)
    shortest = np.zeros_like(q)
    penalty = np.full_like(q, 9)
    for i in range(n):
        d = (q >> (2*i)) & 3
        e = 2*d+2
        o = 9-e
        shortest += np.minimum(e,o)
        penalty = np.minimum(penalty, np.abs(e-o))
    ok[n] = shortest + (1-(shortest&1))*penalty >= 9
    for v in it.permutations(V,n):
        if v[0] != min(v) or v[1] > v[-1]:
            continue
        p = list(zip(v,v[1:]+v[:1]))
        if all(a//2 != b//2 for a,b in p):
            cycles.append([edge(a,b) for a,b in p])
eligible = []
for low in range(0, 4**12, 1<<18):
    a = np.arange(low,low+(1<<18),dtype=np.int32)
    for cyc in cycles:
        t = np.zeros_like(a)
        for j,h in enumerate(cyc):
            t |= ((a >> (2*h)) & 3) << (2*j)
        a = a[ok[len(cyc)][t]]
    eligible.append(a)
a = np.concatenate(eligible)
nlabel = len(a)
del eligible

# Retain the least label in each full octahedral automorphism orbit.
z = np.arange(4**6,dtype=np.int32)
for p in perms:
    for flips in range(8):
        v = [2*p[x//2] + ((x&1)^((flips>>(x//2))&1)) for x in V]
        lo,hi = np.zeros_like(z),np.zeros_like(z)
        for i,(x,y) in enumerate(edges):
            lut = lo if i<6 else hi
            lut |= ((z >> (2*(i%6)))&3) << (2*edge(v[x],v[y]))
        a = a[a <= (lo[a&4095] | hi[a>>12])]
centers = a
D = (centers[:,None] >> (2*np.arange(12))) & 3
S = np.array([D[:,h[0]] + 4*D[:,h[1]] + 16*D[:,h[2]]
              for h in face_edges],dtype=np.uint8).T.copy()
Slist = S.tolist()
active = set(map(int,np.unique(S)))
print("simple cycles by length",dict(Counter(map(len,cycles))),
      "eligible labeled",nlabel,"center representatives",len(S),
      "ordered signatures",len(active),"seconds",round(time.monotonic()-start,1),
      flush=True)

colors = [x for x in range(128) if x.bit_count()==3]
triples = list(it.product(range(35),repeat=3))
def key(t):
    x,y,z = (colors[i] for i in t)
    return ((x&y).bit_count(),(x&z).bit_count(),(y&z).bit_count(),
            (x&y&z).bit_count())
keys = sorted(set(map(key,triples)))
ids = {k:i for i,k in enumerate(keys)}
O = np.array([ids[key(t)] for t in triples],dtype=np.uint8).reshape(35,35,35)
reps = [None]*len(keys)
for t,r in zip(triples,O.ravel().tolist()):
    if reps[r] is None:
        reps[r] = t
assert len(keys)==35
sigperm,orbperm = [],[]
for p in perms:
    m = [pairs.index(tuple(sorted((p[i],p[j])))) for i,j in pairs]
    sigperm.append([sum(((s>>(2*j))&3)<<(2*i) for i,j in enumerate(m))
                    for s in range(64)])
    orbperm.append([int(O[tuple(t[i] for i in p)]) for t in reps])
def perm_mask(mask,pi):
    ans = 0
    while mask:
        bit = mask & -mask
        ans |= 1 << orbperm[pi][bit.bit_length()-1]
        mask ^= bit
    return ans

U = [0]*64
for s in active:
    ds = [(s>>(2*i))&3 for i in range(3)]
    for r,k in enumerate(keys):
        if all(2-d <= t <= 3-d for d,t in zip(ds,k[:3])):
            U[s] |= 1<<r
def mask_ids(m):
    return [i for i in range(35) if (m>>i)&1]
def completion_tables(U):
    # For each signature and each two fixed colors, bitset of admissible
    # colors on the missing axis, including its whole triple-orbit constraint.
    ret = [None]*64
    powers = np.left_shift(np.uint64(1),np.arange(35,dtype=np.uint64))
    for s in active:
        good = np.array([(U[s]>>r)&1 for r in range(35)],dtype=np.uint64)[O]
        ret[s] = [(np.moveaxis(good,i,-1) @ powers).tolist() for i in range(3)]
    return ret
def project(P,rlist):
    # P indexed by XOR difference from the root face. Fix its orbit
    # representative; x,y,z are the colors at the three opposite vertices.
    d0,d1,d2 = P[1][0],P[2][1],P[4][2]
    xy,xz,yz,xyz = P[3][1],P[5][2],P[6][2],P[7][2]
    ans = 0
    for r,A,B,C in rlist:
        X,Y,Z = d0[B][C],d1[A][C],d2[A][B]
        if not (X and Y and Z):
            continue
        found = False
        while X and not found:
            bx = X & -X
            X ^= bx
            x = bx.bit_length()-1
            L,M = Y & xy[x][C], Z & xz[x][B]
            if not M:
                continue
            while L:
                by = L & -L
                L ^= by
                y = by.bit_length()-1
                if M & yz[A][y] & xyz[x][y]:
                    found = True
                    break
        if found:
            ans |= 1<<r
    return ans

np.savez(os.path.join(work,"geometry.npz"),centers=centers,S=S,O=O,
         reps=reps,keys=keys,sigperm=sigperm,orbperm=orbperm,U=np.uint64(U))
history = [U.copy()]
rnd = 0
while True:
    tab = completion_tables(U)
    rout = [[(r,*reps[r]) for r in mask_ids(u)] for u in U]
    raw = np.empty((len(S),8),dtype=np.uint64)
    T = U.copy()
    for i,ss in enumerate(Slist):
        P = [tab[s] for s in ss]
        for f,s in enumerate(ss):
            ans = project([P[f^j] for j in range(8)],rout[s])
            raw[i,f] = ans
            T[s] &= ans
    # Account for all six orderings of every marked face.
    W = T.copy()
    for s in active:
        for pi in range(6):
            W[sigperm[pi][s]] &= perm_mask(T[s],pi)
    np.save(os.path.join(work,"projection_%d.npy"%rnd),raw)
    history.append(W.copy())
    np.save(os.path.join(work,"history.npy"),np.array(history,dtype=np.uint64))
    print("round",rnd+1,
          "universal sizes",sorted(Counter(W[s].bit_count() for s in active).items()),
          "empty projections",int(np.count_nonzero(raw==0)),
          "lost orbit/signature pairs",sum((U[s]^W[s]).bit_count() for s in active),
          "elapsed",round(time.monotonic()-start,1),flush=True)
    if rnd==0:
        base_sizes = {}
        # Exact single-cap antichains; retain one representative and
        # orientation per mask as construction backpointers.
        base = {s:{} for s in active}
        for s in active:
            idx = np.flatnonzero(S.ravel()==s)
            masks,first = np.unique(raw.ravel()[idx],return_index=True)
            for m,k in zip(map(int,masks),first):
                i,f = divmod(int(idx[k]),8)
                for pi in range(6):
                    base[sigperm[pi][s]].setdefault(perm_mask(m,pi),(i,f,pi))
        lines = []
        for s,ms in sorted(base.items()):
            minimal = []
            for m in sorted(ms,key=lambda m:(m.bit_count(),m)):
                if not any((v&m)==v for v in minimal):
                    minimal.append(m)
                    lines.append((s,m,*ms[m]))
            base_sizes[s] = len(minimal)
        np.save(os.path.join(work,"base_min.npy"),np.array(lines,dtype=np.int64))
        print("single-cap minimal-table counts per signature",
              sorted(Counter(base_sizes.values()).items()),flush=True)
    if W==U:
        print("FIXED",all(W[s] for s in active),
              "signature:orbit-mask",[(s,hex(W[s])) for s in sorted(active)],flush=True)
        break
    if any(not W[s] for s in active):
        print("Universal common-orbit shortcut inconclusive; use realizable antichains.",
              "first empty signatures",[s for s in sorted(active) if not W[s]],
              flush=True)
        break
    U = W
    rnd += 1
```
