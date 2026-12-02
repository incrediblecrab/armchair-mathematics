```python
from collections import Counter
from functools import cache
from time import monotonic
import hashlib
import numpy as np

start = monotonic()
deadline = start + 267
goal = 4863
chords = [(a,b) for a in range(12) for b in range(a+1,12) if 1 < b-a < 11]
bit = {e:1<<i for i,e in enumerate(chords)}
ears = [bit[tuple(sorted(((i-1)%12,(i+1)%12)))] for i in range(12)]

@cache
def triang(a,b):
    if b-a <= 2:
        return (0,)
    return tuple(x|y|bit.get((a,k),0)|bit.get((k,b),0)
                 for k in range(a+1,b) for x in triang(a,k) for y in triang(k,b))

def perm(s,h):
    return [bit[tuple(sorted(((s*a+h)%12,(s*b+h)%12)))] for a,b in chords]

def image(x,p):
    y = 0
    while x:
        b = x & -x
        y |= p[b.bit_length()-1]
        x ^= b
    return y

T = sorted(triang(0,11))
assert len(T) == len(set(T)) == 16796 and all(x.bit_count()==9 for x in T)
rot,ref = perm(1,1),perm(-1,0)
orbits,loc = [],{}
for x in T:
    if x in loc:
        continue
    o,y = [],x
    while y not in loc:
        loc[y] = len(orbits),len(o)
        o.append(y)
        y = image(y,rot)
    assert y == x
    orbits.append(o)

m = len(orbits)
J = np.arange(m)
O = np.zeros((m,16),dtype=np.uint64)
for j,o in enumerate(orbits):
    O[j,:len(o)] = o
sizes = np.array(list(map(len,orbits)),dtype=np.int32)
full = (1<<sizes)-1
offset = np.r_[0,np.cumsum(sizes)]
mirror = [loc[image(o[0],ref)][0] for o in orbits]
pop = np.array([i.bit_count() for i in range(4096)],dtype=np.uint8)

def packed(e):
    return np.packbits((O & np.uint64(e)) != 0,axis=1,bitorder="little").view("<u2").ravel()

stars = np.stack([packed(e) for e in ears])
q = pop[stars[1]].astype(int)
assert np.all(pop[stars] == q) and q.sum()==4862
N = np.empty((len(T),m),dtype=np.uint16)
profiles = []
for j,o in enumerate(orbits):
    base = packed(o[0]).astype(np.int32)
    profiles.append((len(o),int(base[j])))
    for i in range(len(o)):
        h = i % sizes
        N[offset[j]+i] = ((base << h) | (base >> (sizes-h))) & full
    assert np.array_equal(N[offset[j+1]-1],packed(o[-1]))

@cache
def table(d,a):
    f = (1<<d)-1
    adj = [((a<<h)|(a>>(d-h))) & f for h in range(d)]
    tab = bytearray(1<<d)
    for u in range(1,1<<d):
        b = u & -u
        v = u ^ b
        tab[u] = max(tab[v],1+tab[v & adj[b.bit_length()-1]])
    return np.frombuffer(bytes(tab),dtype=np.uint8)

B = np.zeros((m,4096),dtype=np.uint8)
for j,(d,a) in enumerate(profiles):
    B[j,:1<<d] = table(d,a)
valid = (B == pop) & (np.arange(4096) <= full[:,None])

@cache
def shifts(d,u):
    f = (1<<d)-1
    return tuple(sorted({((u<<h)|(u>>(d-h))) & f for h in range(d)}))

@cache
def rev(d,u):
    return sum(1<<((-i)%d) for i in range(d) if u>>i&1)

@cache
def reps(d,reflect):
    return tuple(u for u in range(1<<d) if u == shifts(d,u)[0]
                 and (not reflect or u <= shifts(d,rev(d,u))[0]))

seeds,roots,initial = [],[],[]
best = (0,)
for j,o in enumerate(orbits):
    if j > mirror[j]:
        continue
    d = len(o)
    for u in reps(d,j==mirror[j]):
        if u.bit_count() != q[j]+1 or not valid[j,u]:
            continue
        ii = [i for i in range(d) if u>>i&1]
        ell = np.bitwise_and.reduce(N[offset[j]+np.array(ii)],axis=0)
        seeds.append((j,u))
        roots.append(ell)
        initial.append(int(B[J,ell].sum()))
        weights = pop[stars & ell].sum(axis=1,dtype=np.int32) + len(ii) - pop[stars[:,j] & u]
        tip = int(np.argmax(weights))
        if int(weights[tip]) > best[0]:
            best = (int(weights[tip]),j,u,tip)

L = np.stack(roots)
del roots
initial = np.array(initial)
assert len(seeds)==1179 and sum(initial>=goal)==389
manifest = "".join(f"{orbits[j][0]:#x}\t{len(orbits[j])}\t{u:#x}\t{b}\n"
                   for (j,u),b in zip(seeds,initial) if b>=goal)
assert hashlib.sha256(manifest.encode()).hexdigest()=="619a46f0a3b86dec93ad4fea358e0ebfdd5ef722e668359d66651022148fbf2e"
w,j,u,tip = best
seed = [orbits[j][i] for i in range(len(orbits[j])) if u>>i&1]
F = set(seed) | {t for t in T if t&ears[tip] and all(t&s for s in seed)}
assert len(F)==w and all(s&t for s in seed for t in F)
print("reproduced 1179 initial bounds; best seed plus compatible ear star:",
      w,hex(orbits[j][0]),hex(u),"ear tip",tip,flush=True)

active = np.ones(len(seeds),dtype=bool)
trace = hashlib.sha256()
def forbid(ids,reason):
    global B
    for r in ids:
        r = int(r)
        assert active[r]
        active[r] = False
        j,u = seeds[r]
        d = len(orbits[j])
        valid[j,list(shifts(d,u))] = False
        valid[mirror[j],list(shifts(d,rev(d,u)))] = False
        trace.update(f"{reason}:{r};".encode())
    for k in range(12):
        v = valid.reshape(m,-1,2,1<<k)
        v[:,:,1,:] &= v[:,:,0,:]
    B = np.where(valid,pop[None,:],np.uint8(0))
    for k in range(12):
        v = B.reshape(m,-1,2,1<<k)
        np.maximum(v[:,:,1,:],v[:,:,0,:],out=v[:,:,1,:])
    assert np.array_equal(B[J,stars[1]],q)

obits = (1<<np.arange(12)).astype(np.uint16)
ninclude = nreject = 0
def branch(r,order):
    global ninclude,nreject
    ell = L[r]
    while monotonic()<deadline:
        jj,ii = np.nonzero((ell[order,None] & obits)!=0)
        jj = order[jj]
        changed = False
        for a in range(0,len(ii),96):
            if monotonic()>=deadline:
                return False
            js,ix = jj[a:a+96],ii[a:a+96]
            ids = offset[js]+ix
            inc = B[J,N[ids] & ell].sum(axis=1,dtype=np.int32)
            no = inc < goal
            ninclude += len(ids)
            nreject += int(no.sum())
            if np.any(no):
                changed = True
                np.bitwise_and.at(ell,js[no],~obits[ix[no]])
                if int(B[J,ell].sum()) < goal:
                    return True
        if not changed:
            break
    return False

epoch = 0
branched = False
while active.any():
    epoch += 1
    ids = np.flatnonzero(active)
    bounds = B[J,L[ids]].sum(axis=1,dtype=np.int32)
    bad = ids[bounds < goal]
    print("epoch",epoch,"sum over full orbits",int(B[J,full].sum()),
          "roots",len(ids),"direct eliminations",len(bad),
          "max",int(bounds.max()),flush=True)
    if len(bad):
        forbid(bad,"direct")
        continue
    if not branched:
        print("pure propagation fixed point:",len(ids),"roots,",
              len({seeds[int(r)][0] for r in ids}),"shapes",flush=True)
        branched = True
    if monotonic() >= deadline:
        break
    standalone = B[J,N[offset[:-1]]].sum(axis=1,dtype=np.int32)
    order = np.argsort(standalone,kind="stable")
    dead = []
    for r in ids[np.argsort(bounds,kind="stable")]:
        if monotonic()>=deadline:
            break
        if branch(int(r),order):
            dead.append(int(r))
            if len(dead)==24:
                break
    print("branch eliminations",len(dead),"cumulative individual include tests",ninclude,
          "rejected inclusions",nreject,flush=True)
    if not dead:
        break
    forbid(dead,"branch")

live = np.flatnonzero(active)
print("final live",len(live),"shapes",len({seeds[int(r)][0] for r in live}),
      "full-orbit sum",int(B[J,full].sum()),"trace",trace.hexdigest(),
      "seconds",round(monotonic()-start,1),flush=True)
if not len(live):
    assert np.array_equal(B[J,full],q)
    print("Every above-quota seed is impossible in a family of size 4863; exact maximum 4862.")
else:
    counts = B[J,L[live]].sum(axis=1,dtype=np.int32)
    print("remaining seed sizes",dict(sorted(Counter(seeds[int(r)][1].bit_count() for r in live).items())),
          "bounds range",int(counts.min()),int(counts.max()))
    print("surviving row IDs, encoded as bits in the integer:",hex(sum(1<<int(r) for r in live)))
    for k in np.argsort(-counts,kind="stable")[:12]:
        r = int(live[k])
        j,u = seeds[r]
        print("live",hex(orbits[j][0]),hex(u),int(counts[k]))
```
