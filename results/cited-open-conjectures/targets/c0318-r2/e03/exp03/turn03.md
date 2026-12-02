```python
from functools import cache
from collections import Counter
from hashlib import sha256
from random import Random
from time import monotonic

start = monotonic()
rng = Random(130003)
ch = [(i,j) for i in range(13) for j in range(i+2,13) if (i,j)!=(0,12)]
bit = {e:1<<k for k,e in enumerate(ch)}
ear = sum(bit[tuple(sorted(((i-1)%13,(i+1)%13)))] for i in range(13))
@cache
def base(i,j):
    if j-i <= 2: return ((),)
    return tuple(l+r+(((i,k),) if k-i>1 else ())+(((k,j),) if j-k>1 else ())
                 for k in range(i+1,j) for l in base(i,k) for r in base(k,j))
piv = {}
for U in base(0,11):
    D = sorted([1,11]+[j for i,j in U if not i])
    d = sum(1<<j for j in D)
    q = sum(bit[i+1,j+1] for i,j in U if i)
    for x in D:
        t = q | sum(bit[1,j+1] for j in D if 1<j<=x) | sum(bit[0,j+1] for j in D if x<=j<11)
        assert t not in piv
        piv[t] = q,d,x
assert len(piv)==58786
def meet(t,u):
    q,d,x = piv[t]
    p,e,y = piv[u]
    h = d&e
    v = h&~2
    return bool(q&p or min(x,y)>=(v&-v).bit_length()-1 or max(x,y)<=(h&~(1<<11)).bit_length()-1)
rb = [bit[tuple(sorted(((i+1)%13,(j+1)%13)))] for i,j in ch]
def rot(t):
    z = 0
    while t:
        b = t&-t
        z |= rb[b.bit_length()-1]
        t ^= b
    return z
todo = {t for t in piv if (t&ear).bit_count()>=3}
orbits = []
for t in sorted(todo):
    if t not in todo: continue
    a = [t]
    for _ in range(12): a.append(rot(a[-1]))
    assert len(set(a))==13 and rot(a[-1])==t
    todo.difference_update(a)
    orbits.append(a)
N = len(orbits)
assert N==4266
F = (1<<N)-1
ALL = (1<<(13*N))-1
# Bits r*N+i refer to actual pivots, not just ear templates.
tab = [bytearray((13*N+7)//8) for _ in ch]
for i,a in enumerate(orbits):
    for r,t in enumerate(a):
        j = r*N+i
        while t:
            b = t&-t
            tab[b.bit_length()-1][j//8] |= 1<<(j%8)
            t ^= b
tab = [int.from_bytes(v,'little') for v in tab]
ok = []
for a in orbits:
    t,bad = a[0],0
    while t:
        b = t&-t
        bad |= tab[b.bit_length()-1]
        t ^= b
    ok.append(ALL^bad)
def shifted(i,r):
    v = ok[i]
    if not r: return v
    return ((v<<(N*r))&ALL) | (v>>(N*(13-r)))
def fold(v):
    v |= v>>(8*N)
    v |= v>>(4*N)
    v |= v>>(2*N)
    return (v|(v>>N))&F
def pick(v):
    # Deterministic random cyclic starting position.
    z = v >> rng.randrange(N)
    if z:
        j = v.bit_length() - z.bit_length()
        return j+(z&-z).bit_length()-1
    return (v&-v).bit_length()-1
levels = [sum(1<<i for i,a in enumerate(orbits) if (a[0]&ear).bit_count()==k)
          for k in range(7)]
B = 1292
packs = [[] for _ in range(B)]
allowed = [F]*B
removal = [[] for _ in range(B)]
avail = [ALL]*B
def refresh(b):
    pack = packs[b]
    vs = [shifted(i,r) for i,r in pack]
    p = [ALL]
    for v in vs: p.append(p[-1]&v)
    avail[b] = p[-1]
    allowed[b] = fold(p[-1])
    suf = ALL
    h = []
    for j in reversed(range(len(vs))):
        h.append(fold(suf&p[j]))
        suf &= vs[j]
    removal[b] = h[::-1]
def put(b,i,at=None):
    if at is not None:
        packs[b].pop(at)
        refresh(b)
    v = avail[b]
    rs = [r for r in range(13) if (v>>(r*N+i))&1]
    assert rs
    packs[b].append((i,rng.choice(rs)))
    refresh(b)

missing = F
for b in range(B):
    while missing&allowed[b]:
        v = missing&allowed[b]
        for k in (6,5,4,3):
            if v&levels[k]:
                i = pick(v&levels[k])
                break
        put(b,i)
        missing ^= 1<<i
print("initial uncovered orbits",missing.bit_count(),"bin sizes",sorted(Counter(map(len,packs)).items()),flush=True)

# An alternating path ejects at most one pivot per bin. Use distinct
# bins along the path, so the recorded substitution possibilities persist.
def predecessor(v,b,parents):
    while v:
        i = pick(v)
        w = i
        while w in parents and parents[w][0]!=b:
            w = parents[w][2]
        if w not in parents:
            return i
        v ^= 1<<i
    return None

def apply_path(b,i,parents,slot=None):
    while True:
        put(b,i,slot)
        if i not in parents:
            return i
        b,slot,i = parents[i]

def augment():
    global missing
    reached = frontier = missing
    parents = {}
    perm = list(range(B))
    rng.shuffle(perm)
    for depth in range(8):
        for b in perm:
            v = allowed[b]&frontier
            if v:
                i = predecessor(v,b,parents)
                if i is not None:
                    root = apply_path(b,i,parents)
                    missing ^= 1<<root
                    return depth
        nxt = 0
        for b in perm:
            for j,((u,r),a) in enumerate(zip(packs[b],removal[b])):
                if reached>>u&1 or not (a&frontier): continue
                i = predecessor(a&frontier,b,parents)
                if i is not None:
                    parents[u] = b,j,i
                    reached |= 1<<u
                    nxt |= 1<<u
        if not nxt: break
        frontier = nxt
    if parents:
        u = rng.choice(list(parents))
        b,slot,i = parents[u]
        root = apply_path(b,i,parents,slot)
        missing ^= (1<<root)|(1<<u)
    else:
        # Open up a bin rather than treating a failed augmentation as infeasibility.
        b = rng.randrange(B)
        for u,r in packs[b]:
            missing |= 1<<u
        packs[b].clear()
        refresh(b)
    return -1

hist = Counter()
best = missing.bit_count()
while missing and monotonic()-start<252:
    hist[augment()] += 1
    z = missing.bit_count()
    if z<best:
        best=z
        if best%50==0 or best<=3:
            print("uncovered",best,"seconds",round(monotonic()-start,1),flush=True)
    if hist[-1] and sum(hist.values())%250==0 and z:
        for b in rng.sample(range(B),3):
            for i,r in packs[b]: missing |= 1<<i
            packs[b].clear()
            refresh(b)

whole = packs + [[(i,0)] for i in range(N) if missing>>i&1]
seen = set()
h = sha256()
for pack in whole:
    for s in range(13):
        ts = [orbits[i][(r+s)%13] for i,r in pack]
        assert all(not(t&u) and not meet(t,u) for j,t in enumerate(ts) for u in ts[:j])
        assert len(set(ts))==len(ts) and not seen.intersection(ts)
        seen.update(ts)
        h.update(bytes([len(ts)]))
        for t in ts: h.update(t.to_bytes(9,'little'))
assert seen=={t for t in piv if (t&ear).bit_count()>=3}
print("verified residual bins",13*sum(bool(p) for p in whole),"covered",len(seen),
      "augment depths",sorted(hist.items()),"bin-orbit sizes",sorted(Counter(map(len,whole)).items()),
      "digest",h.hexdigest(),flush=True)
```
