```python
from collections import Counter
from functools import cache
from hashlib import sha256
from math import comb
from struct import pack
from tempfile import NamedTemporaryFile
import numpy as np

n = 15
A = 9598
first = (9598, 22858, 1311)
edges = [(i,j) for i in range(n) for j in range(i+2,n) if (i,j) != (0,14)]
bit = {e: 1 << k for k,e in enumerate(edges)}

def image_table(f):
    perm = [bit[tuple(sorted((f(i),f(j))))] for i,j in edges]
    return [[sum(perm[8*h+k] for k in range(min(8,len(edges)-8*h)) if x>>k & 1)
             for x in range(256)] for h in range(12)]

rot = image_table(lambda i: (i+1)%15)
ref = image_table(lambda i: (-i)%15)

def image(x, table):
    return sum(t[b] for t,b in zip(table,x.to_bytes(12,"little")))

@cache
def triang(i,j):
    if j <= i+1:
        return [0]
    out = []
    for k in range(i+1,j):
        e = bit.get((i,k),0) | bit.get((k,j),0)
        right = triang(k,j)
        for x in triang(i,k):
            out.extend((x|e)|y for y in right)
    return out

pending = set(triang(0,14))
triang.cache_clear()
assert len(pending) == comb(26,13)//14 == 742900
T = []
while pending:
    x = pending.pop()
    r = [x]
    y = image(x,rot)
    while y != x:
        pending.remove(y)
        r.append(y)
        y = image(y,rot)
    h = r.index(min(r))
    T.append(r[h:]+r[:h])
T.sort(key=lambda r:r[0])
N = len(T)
ids = np.arange(N)
assert N == 49536 and Counter(map(len,T)) == {5:14,15:49522}
assert T[A][0] == 0x200000000800000fbb
index = {r[0]:i for i,r in enumerate(T)}
mirror = tuple(index[min(image(x,ref) for x in T[i])] for i in first)
print("reflected first triple:",mirror,flush=True)

q = np.array([sum(bool(x & 1) for x in r) for r in T],dtype=np.int16)
assert int(q.sum()) == comb(24,12)//13 == 208012
lo = np.empty((N,15),dtype=np.uint64)
hi = np.empty_like(lo)
sigs = []
for i,r in enumerate(T):
    rr = r*(15//len(r))
    lo[i] = [x & ((1<<64)-1) for x in rr]
    hi[i] = [x>>64 for x in rr]
    sigs.append((len(r),sum(1<<j for j in range(1,len(r)) if r[0] & r[j])))
types = sorted(set(sigs))
ti = {s:t for t,s in enumerate(types)}
typ = np.array([ti[s] for s in sigs],dtype=np.int16)
del sigs

def rol(x,j,l=15):
    return ((x<<j)|(x>>(l-j))) & ((1<<l)-1)

def positions(k):
    while k:
        v = k & -k
        yield v.bit_length()-1
        k ^= v

words = np.arange(32768,dtype=np.uint32)
pop = np.array([i.bit_count() for i in range(32768)],dtype=np.uint8)
canon = {l:np.minimum.reduce([rol(words[:1<<l],j,l) for j in range(l)]) for l in (5,15)}
pat, inv = np.unique(canon[15],return_inverse=True)
inv = inv.reshape(-1).astype(np.uint16)
nt = len(types)
dp = np.zeros((nt,32768),dtype=np.uint8)
rows = []
templates = []
for t,(l,p) in enumerate(types):
    row = [rol(p,j,l) for j in range(l)]
    rows.append(row)
    for j in range(l):
        h = 1<<j
        dp[t,h:2*h] = np.maximum(dp[t,:h],1+dp[t,words[:h]&row[j]])
    end = 1<<l
    templates.append([int(k) for k in np.flatnonzero(
        (canon[l]==words[:end]) & (dp[t,:end]==pop[:end]))])
    if end < 32768:
        dp[t] = np.tile(dp[t,:end],32768//end)

pair = np.empty((nt,nt,len(pat)),dtype=np.uint8)
shifted = [rol(pat,j).astype(np.uint16) for j in range(15)]
for t,ks in enumerate(templates):
    common = np.full((len(ks),len(pat)),32767,dtype=np.uint16)
    for h,k in enumerate(ks):
        for j in positions(k):
            common[h] &= shifted[j]
    sizes = pop[ks,None]
    for u in range(nt):
        pair[t,u] = (sizes+dp[u,common]).max(axis=0)

def cross(i,js):
    hits = ((lo[js]&lo[i,0]) | (hi[js]&hi[i,0])) != 0
    return np.packbits(hits,axis=-1,bitorder="little").view("<u2").reshape(-1)

def pairrow(i,js):
    return pair[typ[i],typ[js],inv[cross(i,js)]].astype(np.int16)

d = dp[typ,-1].astype(np.int16)-q
score = np.zeros(N,dtype=np.int16)
for k in range(64):
    j = (137+1217*k)%N
    score += (ids!=j) & (pairrow(j,slice(None))==q[j]+q)
order = np.lexsort((ids,q,-d,score,d==0))

def match(reserved):
    free = ~np.isin(order,reserved)
    qo,do = q[order],d[order]
    pairs,failed = [],[]
    for pos,i0 in enumerate(order):
        if do[pos] == 0:
            break
        if not free[pos]:
            continue
        i = int(i0)
        free[pos] = False
        candidates = np.flatnonzero(free & (qo>=d[i]) & (do<=q[i]))
        left = 0
        for end in (32,256,2048,len(candidates)):
            right = min(end,len(candidates))
            if right <= left:
                continue
            slots = candidates[left:right]
            js = order[slots]
            good = np.flatnonzero(pairrow(i,js)==q[i]+q[js])
            if len(good):
                h = int(slots[good[0]])
                free[h] = False
                pairs.append((i,int(order[h])))
                break
            left = right
        else:
            failed.append(i)
    assert np.all(do[free]==0)
    return pairs,failed,order[free].tolist()

def cap(w,k):
    s = 32767
    for j in positions(k):
        s &= rol(w,j)
    return s

def mixed_omega(b,c,x,y,bc):
    tb,tc = int(typ[b]),int(typ[c])
    lb,lc = len(T[b]),len(T[c])
    db,dc = dp[tb],dp[tc]
    outer = [rol(bc,j) for j in range(lb)]
    inner = rows[tb]
    best = 0
    def visit(x,y,h):
        nonlocal best
        wy = int(dc[y])
        best = max(best,h+wy,h+int(db[x]))
        while x and h+int(db[x])+wy > best:
            v = x & -x
            j = v.bit_length()-1
            x ^= v
            visit(x&inner[j],y&outer[j],h+1)
    visit(x&((1<<lb)-1),y&((1<<lc)-1),0)
    return best

def absorb(a,pairs):
    ab_all = cross(a,slice(None))
    ex = pair[typ[a],typ,inv[ab_all]].astype(np.int16)-q[a]-q
    eligible = [(b,c) for b,c in pairs if ex[b]<=q[c] and ex[c]<=q[b]]
    eligible.sort(key=lambda z:(sum(int(ex[i]) for i in z),max(int(ex[i]) for i in z),
                                -sum(int(q[i]) for i in z),min(z),max(z)))
    ks = sorted((k for k in templates[typ[a]] if k.bit_count()>q[a]),
                key=lambda k:(-k.bit_count(),k))
    print("absorbing",a,"eligible pairs",len(eligible),"K counts",
          sorted(Counter(k.bit_count() for k in ks).items()),flush=True)
    for attempts,(b,c) in enumerate(eligible,1):
        ab,ac,bc = int(ab_all[b]),int(ab_all[c]),int(cross(b,[c])[0])
        assert int(pair[typ[b],typ[c],inv[bc]]) == int(q[b]+q[c])
        target = int(q[a]+q[b]+q[c])
        profile = []
        for k in ks:
            w = mixed_omega(b,c,cap(ab,k),cap(ac,k),bc)
            if k.bit_count()+w > target:
                break
            profile.append(w)
        else:
            print("passing triple",(a,b,c),"on attempt",attempts,
                  "representatives",[hex(T[i][0]) for i in (a,b,c)],
                  "quotas",q[[a,b,c]].tolist(),"defects",d[[a,b,c]].tolist(),
                  "pair excesses",[int(ex[b]),int(ex[c])],
                  "restricted maxima by |K|",
                  {s:max(v for k,v in zip(ks,profile) if k.bit_count()==s)
                   for s in sorted({k.bit_count() for k in ks})},flush=True)
            return b,c
    return None

triples = [first]
pairs,failed,singles = match(first)
print("first matching:",len(pairs),len(singles),"uncovered",failed,flush=True)
assert (len(pairs),len(singles),failed) == (21163,7206,[20455])
for a in failed.copy():
    p = absorb(a,pairs)
    if p is not None:
        pairs.remove(p)
        triples.append((a,*p))
        failed.remove(a)

if failed and mirror[0] in failed and len(set(first+mirror))==6:
    triples = [first,mirror]
    pairs,failed,singles = match(first+mirror)
    print("matching with both reflected triples reserved:",
          len(pairs),len(singles),"uncovered",failed,flush=True)
    for a in failed.copy():
        p = absorb(a,pairs)
        if p is not None:
            pairs.remove(p)
            triples.append((a,*p))
            failed.remove(a)

if failed:
    print("INCOMPLETE; no claimed upper bound. Remaining marks:",failed)
else:
    blocks = sorted(tuple(sorted(b)) for b in triples+pairs+[(i,) for i in singles])
    assert sorted(i for b in blocks for i in b) == list(range(N))

    # Independent verifier: rebuild each graph directly from chord intersections.
    # A clique can be rotated so its first occupied orbit contains rotation zero.
    nodes = 0
    def verify(block):
        global nodes
        V = [x for i in block for x in T[i]]
        adj = [0]*len(V)
        for j,x in enumerate(V):
            for h in range(j):
                if x & V[h]:
                    adj[j] |= 1<<h
                    adj[h] |= 1<<j
        target = sum(bool(x&1) for x in V)
        assert target == sum(int(q[i]) for i in block)
        def has(P,k):
            global nodes
            nodes += 1
            if P.bit_count() < k:
                return False
            if k <= 1:
                return True
            left = P
            for _ in range(k-1):
                available = left
                while available:
                    v = available & -available
                    left ^= v
                    available &= left & ~adj[v.bit_length()-1]
                if not left:
                    return False
            # The removed vertices are covered by k-1 independent sets.
            while left:
                v = left & -left
                left ^= v
                P ^= v
                if has(P & adj[v.bit_length()-1],k-1):
                    return True
            return False
        remaining = (1<<len(V))-1
        off = 0
        for i in block:
            assert not has(remaining & adj[off],target), ("overtight block",block)
            remaining ^= ((1<<len(T[i]))-1)<<off
            off += len(T[i])
        return target

    hist = Counter()
    bounds = Counter()
    for b in blocks:
        w = verify(b)
        hist[len(b),w] += 1
        bounds[len(b)] += w
    assert sum(bounds.values()) == 208012
    raw = b"".join(pack("<B"+"H"*len(b),len(b),*b) for b in blocks)
    with NamedTemporaryFile(prefix="kalai15-verified-",suffix=".bin",delete=False) as f:
        f.write(raw)
        artifact = f.name
    print("VERIFIED triples:",triples)
    print("verified (block length,clique number): count",sorted(hist.items()))
    print("bounds by length:",sorted(bounds.items()),"total",sum(bounds.values()),
          "orbits",sum(map(len,blocks)),"triangulations",sum(map(len,T)),
          "independent verifier nodes",nodes)
    print("partition SHA-256:",sha256(raw).hexdigest(),
          "bytes",len(raw),"artifact",artifact,flush=True)
```
