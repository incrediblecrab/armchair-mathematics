```python
from itertools import combinations
from functools import lru_cache
from collections import Counter
from hashlib import sha256
import numpy as np

# Glue complete odd rows around H. Check each chosen mark against *all*
# incident odd rows, not just those requested for completion.
X = bytes(range(16))
edges = list(combinations(X, 2))
eid = {e:i for i,e in enumerate(edges)}
Kord, Hord = 2688, 322560
rot = lambda x,k: (x+k)%13 if x<13 else x
xor = [bytes.maketrans(X, bytes(x^a for x in X)) for a in X]

@lru_cache(None)
def frame3(a,b,c):
    return frozenset((0,a,b,a^b,c,c^a,c^b,c^a^b))

@lru_cache(None)
def frame4(a,b,c,d):
    vals = [0]
    for v in (a,b,c,d):
        vals += [x^v for x in vals]
    assert len(set(vals)) == 16
    return bytes.maketrans(bytes(vals), X)

def reduce(v):
    # The affine fourth point of positions 13,14,15 is unique. Rotate
    # it into position 0, then normalize the remaining affine frame.
    w = v.translate(xor[v[13]])
    a,b = w[14],w[15]
    k = w.index(a^b)
    assert k < 13
    w = w[k:13]+w[:k]+w[13:]
    c = w[1]
    plane = frame3(a,b,c)
    d = next(y for y in w[2:13] if y not in plane)
    return w.translate(frame4(a,b,c,d)), k

def adjacent(v):
    b = bytearray(v)
    for i,j in edges:
        b[i],b[j] = b[j],b[i]
        yield reduce(bytes(b))
        b[i],b[j] = b[j],b[i]

# For R=ell^k t S modulo right H, transport p(S) to its entry in R.
F = []
for a,b in edges:
    t = [b if x==a else a if x==b else x for x in X]
    for k in range(13):
        g = [rot(t[x],-k) for x in X]
        F.append([eid[tuple(sorted((g[i],g[j])))] for i,j in edges])
F = np.array(F,dtype=np.uint8)
Finv = np.argsort(F,axis=1).astype(np.uint8)
root = reduce(X)[0]
pool = sorted({z for z,_ in adjacent(root)})
rng = np.random.Generator(np.random.PCG64(160413))
requested = [pool[int(i)] for i in rng.permutation(len(pool))[:40]]
stars = [[z for z,_ in adjacent(v)] for v in requested]
V = sorted({z for star in stars for z in star})
vi = {v:i for i,v in enumerate(V)}
ri = {r:i for i,r in enumerate(requested)}
R = np.empty((len(V),120),dtype=np.int32)
A = np.empty_like(R,dtype=np.int16)
internal = np.zeros((len(V),120),dtype=bool)
for i,v in enumerate(V):
    seen = {}
    for j,(r,k) in enumerate(adjacent(v)):
        h = ri.setdefault(r,len(ri))
        R[i,j],A[i,j] = h,13*j+k
        for prev in seen.get(h,()):
            internal[i] |= F[A[i,j]]==F[prev]
        seen.setdefault(h,[]).append(A[i,j])
print("rows around H, requested, candidate variables, incident reduced rows:",
      len(pool),len(requested),len(V),len(ri),flush=True)

used = np.zeros((len(ri),120),dtype=bool)
mark = np.full(len(V),-1,dtype=np.int16)
def available(i):
    return np.flatnonzero(~internal[i] & ~np.any(used[R[i,:,None],F[A[i]]],axis=0))
def legal(i,q):
    return not internal[i,q] and not used[R[i],F[A[i],q]].any()
def put(i,q):
    assert mark[i]<0 and legal(i,q)
    used[R[i],F[A[i],q]] = True
    mark[i] = q
def pop(i):
    q = int(mark[i])
    assert q>=0
    used[R[i],F[A[i],q]] = False
    mark[i] = -1
    return q

completed, skipped, stalled = [], [], []
repairs = 0
for h,star in enumerate(stars):
    vs = [vi[v] for v in star]
    if len(set(vs)) != 120:
        skipped.append(h)
        continue
    acts = {}
    for i in vs:
        s, = np.flatnonzero(R[i]==h)
        acts[i] = A[i,s]
    blank = [i for i in vs if mark[i]<0]
    assert len(blank)==120-int(used[h].sum())
    for attempt in range(5):
        new = []
        for i in rng.permutation(blank).tolist():
            opts = available(i)
            if len(opts):
                put(i,int(rng.choice(opts)))
                new.append(i)
                continue
            # Displace a newly chosen variable while preserving the other
            # completed stars. Retest both marks on all their incident rows.
            for j in rng.permutation(new).tolist():
                old = pop(j)
                want = int(Finv[acts[i],F[acts[j],old]])
                if legal(i,want):
                    put(i,want)
                    opts = available(j)
                    if len(opts):
                        put(j,int(rng.choice(opts)))
                        new.append(i)
                        repairs += 1
                        break
                    pop(i)
                put(j,old)
            else:
                break
        if len(new)==len(blank):
            assert used[h].all()
            completed.append(h)
            break
        for i in new:
            pop(i)
    else:
        stalled.append(h)
print("completed, repeated-variable skips, repair-budget stalls:",
      completed,skipped,stalled,"successful displacements:",repairs,flush=True)

# Independent verifier: enumerate incidences from the chosen even cosets
# afresh, acting on the two edge endpoints directly rather than using F.
# Each (reduced odd row, transported edge) represents 13*|K| odd targets.
mask = {}
table = bytearray()
for i in np.flatnonzero(mark>=0):
    v = V[i]
    p,q = edges[mark[i]]
    table.extend(v+bytes((int(mark[i]),)))
    for (a,b),(r,k) in zip(edges,adjacent(v)):
        def image(x):
            return rot(b if x==a else a if x==b else x,-k)
        col = eid[tuple(sorted((image(p),image(q))))]
        bit = 1<<col
        before = mask.get(r,0)
        assert not before & bit, (v,r,(a,b),col)
        mask[r] = before | bit
hist = Counter(m.bit_count() for m in mask.values())
hist[0] = 2494800-len(mask)
n = int((mark>=0).sum())
assert all(mask[requested[h]].bit_count()==120 for h in completed)
assert sum(k*v for k,v in hist.items())==120*n==int(used.sum())
assert sum(hist.values())==2494800
print("verified assigned reduced variables, even centers, distinct odd products:",
      n,n*13*Kord,120*n*13*Kord)
print("fully covered reduced rows and odd targets in those rows:",
      hist[120],hist[120]*13*Hord)
print("occupancy histogram (transported edges, reduced rows):",sorted(hist.items()))
print("SHA256 of sorted 16-byte canonical representatives + 1-byte edge indices:",
      sha256(table).hexdigest())
```
