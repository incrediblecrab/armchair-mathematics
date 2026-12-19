```python
import itertools, random, time
from collections import Counter
import numpy as np

start = time.monotonic()
N, F = 65536, 65535
X = np.arange(N, dtype=np.int32)
rank = np.fromiter((i.bit_count() for i in range(N)), np.uint8, N)

def orb(a):
    s = [a]
    for k,m in ((1,0x5555),(2,0x3333),(4,0x0f0f),(8,0x00ff)):
        s += [((b&m)<<k) | ((b>>k)&m) for b in s]
    return sorted(set(s))

oid = np.full(N, -1, np.int32)
orbs, reps = [], []
for a in range(N):
    if oid[a] < 0:
        o = orb(a)
        oid[o] = len(orbs)
        orbs.append(o)
        reps.append(a)
R = np.array(reps)
sz = np.array([len(o) for o in orbs])
comp = oid[F ^ R]
I7 = np.flatnonzero(rank[R] == 7)
O = np.array([orbs[i] for i in I7])
assert O.shape == (715,16)
off = np.flatnonzero(rank[R] != 8)

perms = []
for basis in itertools.permutations(range(1,16),4):
    p = [0]
    for b in basis:
        if b in p:
            break
        p += [i^b for i in p]
    else:
        perms.append(p)
assert len(perms) == 20160
gidx = np.arange(len(perms))
bits = (1 << np.array(perms,dtype=np.int32)).astype(np.uint16)
def lut(b):
    h = np.zeros((len(perms),256),np.uint16)
    for j in range(8):
        k = 1 << j
        h[:,k:2*k] = h[:,:k] | b[:,j,None]
    return h
A, B = lut(bits[:,:8]), lut(bits[:,8:])
def act(g,i):
    a = R[i]
    return oid[A[g,a&255] | B[g,a>>8]]

pinv = {tuple(p):i for i,p in enumerate(perms)}
inv = np.array([pinv[tuple(np.argsort(p))] for p in perms])
typ = np.full(len(R),-1)
back = np.full(len(R),-1)
types, stabs, canon2 = [], {}, {}
for i in off:
    if typ[i] >= 0:
        continue
    dest = act(gidx,i)
    d, at = np.unique(dest,return_index=True)
    typ[d], back[d] = i,inv[at]
    assert np.all(act(back[d],d)==i)
    types.append(i)
    g = stabs[i] = gidx[dest==i]
    c = np.full(len(R),-1)
    for j in off:
        if c[j]<0:
            c[act(g,j)] = j
    canon2[i] = c

def canon(i,j):
    def orient(a,b):
        return (int(typ[a]),int(canon2[typ[a]][act(back[a],b)]))
    return min(orient(i,j),orient(j,i),orient(comp[i],comp[j]),orient(comp[j],comp[i]))

def host(pins):
    h = rank == 8
    for i in pins:
        for a in orbs[i]:
            if a.bit_count()<8:
                h &= (X&a)!=a
            else:
                h &= (X&a)!=X
    for i in pins:
        h[orbs[i]] = True
    return h

def pack(v):
    return int.from_bytes(np.packbits(v,bitorder="little").tobytes(),"little")
lo = [pack((X & (1<<j))==0) for j in range(16)]
low = pack(rank<=6)
orders = []
rng = random.Random(1707001)
for k in range(256):
    p = list(range(16))
    if k:
        rng.shuffle(p)
    orders.append(p)

def matrices(h,g,n):
    # The group may preserve the host up to complementation; use it
    # only to average inequalities, not to constrain member selections.
    labels = I7.copy()
    for chunk in np.array_split(g,max(1,(len(g)+63)//64)):
        labels = np.minimum(labels,act(chunk[:,None],I7[None,:]).min(0))
    _, cls = np.unique(labels,return_inverse=True)
    width = np.bincount(cls)
    idx = np.argsort(cls,kind="stable")
    offst = np.r_[0,np.cumsum(width)[:-1]]
    cols = O[idx].ravel()
    e = pack(h)
    D,T = [],[]
    for order in orders[:n]:
        f = e
        for j in order:
            k = 1<<j
            move = ((f>>k)&lo[j]) & ~f
            f ^= move | (move<<k)
        l = (f&low).bit_count()
        bv = np.unpackbits(np.frombuffer(f.to_bytes(8192,"little"),np.uint8),bitorder="little")
        c = np.add.reduceat(bv[cols].reshape(-1,16).sum(1,dtype=np.int64),offst)
        D.append(10*(l-8008))
        T.append(10*c-48*width)
    return np.array(D,dtype=np.int64), np.array(T,dtype=np.int64)

def bound(D,T,steps,stop):
    # Replayable integer greedy joint-order certificate. The return is
    # an upper bound rounded DOWN since Delta is an integer.
    v = D + np.maximum(T,0).sum(1)
    i = int(v.argmin())
    best = int(v[i])
    u,z = T[i].copy(),int(D[i])
    for k in (16,64,256):
        if k<=len(D):
            best = min(best,int((D[:k].sum()+np.maximum(T[:k].sum(0),0).sum())//k))
    for k in range(2,steps+1):
        if best<=stop:
            break
        v = z+D+np.maximum(T+u,0).sum(1)
        i = int(v.argmin())
        z += int(D[i])
        u += T[i]
        best = min(best,int(v[i])//k)
    return best

single = {}
for i in types:
    t = typ[comp[i]]
    if t in single:
        single[i] = single[t]
        continue
    h = host([i])
    b = 10*(int(h.sum())-8008)
    if b > -156:
        b = min(b,bound(*matrices(h,stabs[i],256),128,-156))
    single[i] = b

pairs = set()
total = bypass = 0
for i in types:
    for j in np.flatnonzero(canon2[i]==np.arange(len(R))):
        if i==j or canon(i,j)!=(i,j):
            continue
        a = int(R[i])
        if any((a&b)==a or (a&b)==b for b in orbs[j]):
            continue
        total += 1
        # Removing the second pin orbit costs <=10|orbit| in Delta.
        if min(single[i]+10*int(sz[j]),single[typ[j]]+10*int(sz[i]))<5:
            bypass += 1
        else:
            pairs.add((int(i),int(j)))
ref = canon(oid[0x357],oid[0x77b])
print("all off-rank types",len(types),"canonical compatible pairs",total,
      "excluded by single+pin cost",bypass,"remaining",len(pairs),
      "reference",tuple(hex(int(R[i])) for i in ref),flush=True)
print("remaining rank pairs",sorted(Counter(tuple(sorted((int(rank[R[i]]),int(rank[R[j]]))))
                                           for i,j in pairs).items()),flush=True)
print("single bounds not sufficient to absorb an arbitrary second pin:",
      [(hex(int(R[i])),single[i]) for i in types if single[i]>-156],flush=True)

def pairstab(i,j):
    a,b = act(gidx,i),act(gidx,j)
    c,d = comp[i],comp[j]
    return gidx[((a==i)&(b==j))|((b==i)&(a==j))|((a==c)&(b==d))|((b==c)&(a==d))]

pending, hard = [], []
hist = Counter()
for i,j in sorted(pairs,key=lambda p:(p!=ref,p)):
    if time.monotonic()-start>225:
        pending.append((i,j))
        continue
    h = host([i,j])
    cap = 10*(int(h.sum())-8008)
    if cap>=5:
        g = pairstab(i,j)
        cap = min(cap,bound(*matrices(h,g,64),32,4))
    if cap>=5:
        hard.append((i,j,cap))
    hist['certified' if cap<5 else 'pending refinement']+=1

print("64-order screen",dict(hist),"not screened",len(pending),flush=True)
print("hardest screened (integer upper bound, canonical masks):",
      [(b,hex(int(R[i])),hex(int(R[j]))) for i,j,b in
       sorted(hard,key=lambda z:-z[2])[:35]],flush=True)
print("elapsed",round(time.monotonic()-start,2))
```
