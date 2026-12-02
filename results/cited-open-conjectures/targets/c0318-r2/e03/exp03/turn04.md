```python
from collections import defaultdict, Counter, deque
from functools import cache
from hashlib import sha256
from random import Random
from time import monotonic
import numpy as np
from scipy.optimize import linprog
from scipy.sparse import csc_matrix

start = monotonic()
n, K, B = 13, 16796, 1292
ch = [(i,j) for i in range(n) for j in range(i+2,n) if (i,j)!=(0,12)]
bit = {e:1<<k for k,e in enumerate(ch)}
ear = [bit[tuple(sorted(((i-1)%n,(i+1)%n)))] for i in range(n)]

@cache
def tri(i,j):
    if j-i<=2: return ((),)
    return tuple(l+r+(((i,k),) if k-i>1 else ())+(((k,j),) if j-k>1 else ())
                 for k in range(i+1,j) for l in tri(i,k) for r in tri(k,j))

piv = {}
for U in tri(0,11):
    D = sorted([1,11]+[j for i,j in U if i==0])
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

def rotm(m,r): return ((m<<r)|(m>>(13-r)))&8191
rb = [bit[tuple(sorted(((i+1)%13,(j+1)%13)))] for i,j in ch]
def rot(t):
    z = 0
    while t:
        b = t&-t
        z |= rb[b.bit_length()-1]
        t ^= b
    return z

res = {}
for t in piv:
    m = sum(1<<i for i,b in enumerate(ear) if b&t)
    if m.bit_count()>=3: res[t] = m
shapes = sorted({min(rotm(m,r) for r in range(13)) for m in set(res.values())})
sid = {m:i for i,m in enumerate(shapes)}
orient = []
group = [[] for _ in shapes]
for t,m in sorted(res.items()):
    if m not in sid: continue
    orbit = [t]
    for _ in range(12): orbit.append(rot(orbit[-1]))
    assert len(set(orbit))==13 and rot(orbit[-1])==t
    group[sid[m]].append(len(orient))
    orient.append(orbit)
assert {t for orb in orient for t in orb}==set(res) and len(res)==13*4266

# Use a preliminary packing only to choose a small, rotation-closed
# set of pivots on which to branch. No LP objective is an upper bound.
items = [(s,r,rotm(m,r)) for s,m in enumerate(shapes) for r in range(13)]
tpl = defaultdict(list)
def visit(ss,rr,mask,first):
    tpl[ss].append(rr)
    if 13-mask.bit_count()<3: return
    for j in range(first,len(items)):
        s,r,m = items[j]
        if not m&mask: visit(ss+(s,),rr+(r,),mask|m,j+1)
for s,m in enumerate(shapes): visit((s,),(0,),m,13*s)
keys = sorted(tpl)
I,J = [],[]
for j,key in enumerate(keys):
    for i in key: I.append(i); J.append(j)
A = csc_matrix((np.ones(len(I)),(I,J)),shape=(len(shapes),len(keys)))

rng = Random(86001)
buckets = [g.copy() for g in group]
packs, blocked = [],set()
def choose(k):
    for attempt in range(90):
        rr = rng.choice(tpl[k])
        used, chosen, indexes = 0, [], []
        for s,r in zip(k,rr):
            if not buckets[s]: break
            j = rng.randrange(len(buckets[s]))
            o = buckets[s][j]
            t = orient[o][r]
            if t&used or (s,j) in indexes: break
            used |= t
            chosen.append((o,r))
            indexes.append((s,j))
        else:
            for s,j in sorted(indexes,reverse=True): buckets[s].pop(j)
            return chosen
    return None

for phase in range(75):
    c = list(map(len,buckets))
    if not sum(c) or len(packs)+sum(c)<=B: break
    ids = [j for j,k in enumerate(keys) if j not in blocked and
           all(c[s]>=k.count(s) for s in set(k))]
    obj = [1+0.0005*rng.random() for j in ids]
    lp = linprog(obj,A_eq=A[:,ids],b_eq=c,bounds=(0,None),method="highs")
    assert lp.success
    active = [(ids[i],int(z+1e-7)) for i,z in enumerate(lp.x) if z>=1-1e-7]
    if not active:
        i = max(range(len(ids)),key=lambda i:lp.x[i])
        active = [(ids[i],1)]
    rng.shuffle(active)
    active.sort(key=lambda jz:-len(keys[jz[0]]))
    for j,amount in active:
        for _ in range(amount):
            pack = choose(keys[j])
            if pack is None:
                blocked.add(j)
                break
            packs.append(pack)
packs.extend([(o,0)] for g in buckets for o in g)
packs.sort(key=lambda p:-len(p))
primary = packs[:B]
rest = sorted(o for p in packs[B:] for o,r in p)
assert sorted(o for p in primary for o,r in p)+[] == sorted(set(range(4266))-set(rest))
rows = sorted(t for o in rest for t in orient[o])
bins = [tuple(orient[o][(i+r)%13] for o,i in p) for p in primary for r in range(13)]
assert len(bins)==K
seen = set(rows)
h = sha256()
for p in bins:
    assert not seen.intersection(p)
    assert all(not(t&u) and not meet(t,u) for j,t in enumerate(p) for u in p[:j])
    seen.update(p)
    h.update(bytes([len(p)])+b''.join(t.to_bytes(9,'little') for t in p))
assert seen==set(res)
print("no-exception branch verified:",len(bins),"bins; exceptions",len(rows),
      "pivots in",len(rest),"orbits; base packing digest",h.hexdigest(),flush=True)

# Condition on one unassigned pivot t. In each primary bin discard
# precisely the pivots disjoint from t. Each unassigned pivot u meeting t
# may be placed in any bin where it misses every surviving layer.
layers = max(map(len,bins))
tab = [[bytearray((K+7)//8) for _ in ch] for _ in range(layers)]
for j,p in enumerate(bins):
    for k,t in enumerate(p):
        while t:
            b = t&-t
            tab[k][b.bit_length()-1][j//8] |= 1<<(j%8)
            t ^= b
tab = [[int.from_bytes(b,'little') for b in a] for a in tab]
def hits(u,a):
    v = 0
    while u:
        b = u&-u
        v |= a[b.bit_length()-1]
        u ^= b
    return v
H = {u:tuple(hits(u,a) for a in tab) for u in rows}
full = (1<<K)-1
def match(opts):
    free = full
    owner = {}
    for u in sorted(opts,key=lambda u:(opts[u].bit_count(),u)):
        end = opts[u]&free
        if end:
            b = end&-end
            free ^= b
            owner[b.bit_length()-1] = u
            continue
        queue, parent, scanned = deque([u]),{u:None},0
        while queue:
            w = queue.popleft()
            end = opts[w]&free
            if end:
                b = end&-end
                free ^= b
                j = b.bit_length()-1
                while True:
                    owner[j] = w
                    if w==u: break
                    w,j = parent[w]
                break
            nxt = opts[w]&~scanned
            scanned |= nxt
            while nxt:
                b = nxt&-nxt
                nxt ^= b
                j = b.bit_length()-1
                v = owner[j]
                if v not in parent:
                    parent[v] = w,j
                    queue.append(v)
        else:
            return None
    return owner

fail, sizes = [],[]
witness = sha256()
for o in rest:
    t = orient[o][0]
    ht = H[t]
    opts = {}
    for u in rows:
        if not u&t: continue
        bad = 0
        for a,b in zip(ht,H[u]): bad |= a&b
        opts[u] = full^bad
    assign = match(opts)
    if assign is None:
        fail.append(hex(t))
        continue
    assert set(assign.values())==set(opts) and len(assign)==len(opts)
    assert all(not (u&v) and not meet(u,v) for j,u in assign.items() for v in bins[j] if v&t)
    witness.update(t.to_bytes(9,'little'))
    for j,u in sorted(assign.items()):
        witness.update(j.to_bytes(2,'little')+u.to_bytes(9,'little'))
    sizes.append(len(opts))
print("conditional branches verified/required",len(sizes),len(rest),
      "conditional extra row min/max",(min(sizes),max(sizes)) if sizes else None,
      "certificate digest",witness.hexdigest(),"first failures",fail[:8],
      "seconds",round(monotonic()-start,1),flush=True)
print("all no-two-ear interval assignments bounded by 16796:",not fail)
```
