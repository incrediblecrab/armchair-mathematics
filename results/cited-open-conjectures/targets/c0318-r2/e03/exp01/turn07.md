```python
from functools import cache
from itertools import combinations
from bisect import bisect_left
from math import comb
from random import Random
from collections import Counter, deque
from time import monotonic
import numpy as np

start = monotonic()
def elapsed():
    return round(monotonic()-start,1)
def bits(x):
    while x:
        z = x & -x
        yield z.bit_length()-1
        x ^= z

ch = [(a,b) for a in range(13) for b in range(a+2,13) if (a,b)!=(0,12)]
bit = {e:1<<j for j,e in enumerate(ch)}
@cache
def tri(a,b):
    if b-a<=2:
        return (0,)
    return tuple(x|y|bit.get((a,k),0)|bit.get((k,b),0)
                 for k in range(a+1,b) for x in tri(a,k) for y in tri(k,b))
T = sorted(tri(0,12))
ea,eb = bit[0,2],bit[1,3]
rot = [bit[tuple(sorted(((a+1)%13,(b+1)%13)))] for a,b in ch]
A = [t for t in T if t&ea]
rng = Random(613)
rng.shuffle(A)
B = [sum(rot[j] for j in bits(t)) for t in A]
O = [t for t in T if not t&(ea|eb)]
m = len(A)
U = (1<<m)-1
unit = [1<<j for j in range(m)]
assert m==16796 and len(O)==25194 and set(B)=={t for t in T if t&eb}
assert all(not a&b for a,b in zip(A,B))
def cols(V):
    c = [0]*65
    for i,t in enumerate(V):
        z = 1<<i
        for j in bits(t):
            c[j] |= z
    return c
def hit(t,c):
    h = 0
    for j in bits(t):
        h |= c[j]
    return h
ca,cb = cols(A),cols(B)
oa,ob = ([U^hit(t,c) for t in O] for c in (ca,cb))
ab,ba = ([U^hit(t,c) for t in V] for V,c in ((A,cb),(B,ca)))

def right(x,k):
    return (x>>k)|((x&((1<<k)-1))<<(m-k))
def left(x,k):
    return ((x<<k)&U)|(x>>(m-k))
def offsets(BB,ks):
    result = []
    for k in ks:
        b = bytearray((m+7)//8)
        for i,a in enumerate(A):
            if not a&BB[(i+k)%m]:
                b[i>>3] |= 1<<(i%8)
        result.append((k,int.from_bytes(b,"little")))
    return result
M = offsets(B,rng.sample(range(1,m),128))
def savings(a,b,matches,detail=False):
    empty = a&b
    l,r = b&~a,a&~b
    l0,r0 = l,r
    for k,c in matches:
        z = l&c&right(r,k)
        if z:
            l ^= z
            r ^= left(z,k)
    k = empty.bit_count()+(l0^l).bit_count()
    if detail:
        return k,empty|(l0^l)|(r0^r)
    return k
loss = [savings(a,b,M) for a,b in zip(oa,ob)]
order = sorted(range(len(O)),key=loss.__getitem__)
O,oa,ob,loss = ([v[i] for i in order] for v in (O,oa,ob,loss))
co = cols(O)
N = len(O)
FULL = (1<<N)-1
@cache
def prefix(y):
    return (1<<bisect_left(loss,y))-1

# Reproduce the exhaustive sieve, then refine surviving pools using exact
# outsider sets (not sums of triple multiplicities or rounded loss bins).
trip = [(a,b,c) for c in range(2,65) for b in range(1,c) for a in range(b)]
tm = [co[a]&co[b]&co[c] for a,b,c in trip]
W3 = np.array([s.bit_count() for s in tm],dtype=np.int32)
levels = list(range(128,8193,128))+[9216,10240,12288,14336,16796,25195]
WL = np.array([[(v&prefix(y)).bit_count() for v in tm] for y in levels],dtype=np.int32)
C = np.array([[comb(i,j) for i in range(66)] for j in range(6)],dtype=np.int32)
tt = np.array([list(bits(t)) for t in O],dtype=np.int32).T
W = {}
for k in (4,5):
    w = np.zeros(comb(65,k),dtype=np.int32)
    for pos in combinations(range(10),k):
        np.add.at(w,sum(C[j,tt[i]] for j,i in enumerate(pos,1)),1)
    W[k] = w
pos3 = list(combinations(range(5),3))
common = []
for s in range(1024):
    mask = 31
    for j,q in enumerate(pos3):
        if s>>j&1:
            mask &= sum(1<<i for i in q)
    common.append(bool(mask))
common = np.array(common)
tab = np.array(trip,dtype=np.int32).T
stats = Counter()
pools = []
for d in range(3,64):
    a,b,c = tab[:,:comb(d,3)]
    for e in range(d+1,65):
        p = (a,b,c,d,e)
        def ind(q):
            return sum(C[k,p[i]] for k,i in enumerate(q,1))
        rows = np.stack(np.broadcast_arrays(*(ind(q) for q in pos3)))
        vals = W3[rows]
        upper = vals.sum(axis=0,dtype=np.int32)
        for q in combinations(range(5),4):
            upper -= 3*W[4][ind(q)]
        upper += 6*W[5][ind(range(5))]
        sig = sum((v>0).astype(np.int32)<<j for j,v in enumerate(vals))
        stats["panels"] += len(a)
        active = np.flatnonzero((~common[sig])&(upper>loss[0]))
        while len(active):
            u = upper[active]
            bucket = np.searchsorted(levels,u)
            counts = WL[bucket[None,:],rows[:,active]]
            ss = sum((v>0).astype(np.int32)<<j for j,v in enumerate(counts))
            new = np.minimum(u,counts.sum(axis=0,dtype=np.int32))
            viable = (~common[ss])&(new>loss[0])
            stay = viable & (np.searchsorted(levels,new)==bucket)
            for i,cap in zip(active[stay],new[stay]):
                stats["coarse residual"] += 1
                panel = (int(a[i]),int(b[i]),int(c[i]),d,e)
                P = 0
                for j in rows[:,i]:
                    P |= tm[j]
                u0 = int(cap)
                while u0>loss[0]:
                    P &= prefix(u0)
                    v = P.bit_count()
                    if v>=u0:
                        break
                    u0 = v
                if u0>loss[0] and all(P&~co[j] for j in panel):
                    pools.append((panel,P,u0))
            go = viable&~stay
            active = active[go]
            upper[active] = new[go]
assert stats["panels"]==8259888 and stats["coarse residual"]==66785
print("exact individual-loss sieve: residual panels",len(pools),"largest outsider bound",
      max((u for _,_,u in pools),default=0),"seconds",elapsed(),flush=True)
del W,WL,tt

# One reusable packing for whole batches of panels. Pair the stars, and put
# multiple outsiders in a row only after checking that all its chords are
# disjoint from each existing member's. A deferred h can invalidate many
# star rows at once. Count these losses conditionally for EACH panel.
def lowest(z):
    return (z&-z).bit_length()-1
def makepack(P,seed):
    rr = Random(seed)
    ids = list(bits(P))
    rr.shuffle(ids)
    ids.sort(key=lambda i:((oa[i]&ob[i]).bit_count(),min(oa[i].bit_count(),ob[i].bit_count())))
    fa = fb = U
    who,mate,back = ([-1]*m for _ in range(3))
    D = []
    for i in ids:
        a,b = oa[i]&fa,ob[i]&fb
        both = a&b
        if both:
            u = v = lowest(both)
        else:
            rev = a.bit_count()>b.bit_count()
            cand,opp,adj = (b,a,ba) if rev else (a,b,ab)
            pair = None
            for z,k in enumerate(bits(cand)):
                opts = adj[k]&opp
                if opts:
                    pair = (k,lowest(opts))
                    break
                if z>=95:
                    break
            if pair is None:
                D.append(i)
                continue
            u,v = pair[::-1] if rev else pair
        who[u],mate[u],back[v] = i,v,u
        fa ^= unit[u]
        fb ^= unit[v]
    rows = [ab[u] if i<0 else ab[u]&ob[i] for u,i in enumerate(who)]
    loose = []
    for u in bits(fa):
        opts = rows[u]&fb
        if opts:
            v = u if opts&unit[u] else lowest(opts)
            mate[u],back[v] = v,u
            fb ^= unit[v]
        else:
            loose.append(u)
    for root in loose:
        q,seen,pred = deque([root]),U,{}
        while q:
            u = q.popleft()
            new = rows[u]&seen
            end = new&fb
            if end:
                v = lowest(end)
                fb ^= unit[v]
                while True:
                    old = mate[u]
                    mate[u],back[v] = v,u
                    if old<0:
                        break
                    v,u = old,pred[old]
                break
            seen ^= new
            for v in bits(new):
                pred[v] = u
                q.append(back[v])
        else:
            u = root
            while u>=0:
                v,w = u,back[u]
                if not rows[u]&unit[v]:
                    D.append(who[u])
                    who[u] = -1
                    rows[u] = ab[u]
                back[v],mate[u] = u,v
                if w<0:
                    fb ^= unit[v]
                u = w
    assert not fb and set(mate)==set(range(m))
    BB = [B[v] for v in mate]
    cm = cols(BB)
    occupants = [[i] if i>=0 else [] for i in who]
    oc = cols([O[i] if i>=0 else 0 for i in who])
    deferred = []
    for i in D:
        opts = oa[i]&~(hit(O[i],cm)|hit(O[i],oc))
        if not opts:
            deferred.append(i)
            continue
        u = lowest(opts)
        occupants[u].append(i)
        for j in bits(O[i]):
            oc[j] |= unit[u]
    assert sorted(ids)==sorted(deferred+[i for g in occupants for i in g])
    for u,g in enumerate(occupants):
        t = A[u]
        assert not t&BB[u]
        t |= BB[u]
        for i in g:
            assert not O[i]&t
            t |= O[i]
    dm = sum(1<<i for i in deferred)
    # First try treating the union as a single pool. Only evaluate individual
    # panels if that strictly stronger bound fails.
    matches = offsets(BB,rr.sample(range(1,m),56))
    @cache
    def branch(i):
        h = O[i]
        saved,involved = savings(oa[i],U^hit(h,cm),matches,True)
        blockers = 0
        for u in bits(involved & hit(h,oc)):
            for v in occupants[u]:
                if O[v]&h:
                    blockers |= 1<<v
        # Branch on the first deferred outsider selected, in numeric order.
        others = (dm&hit(h,co)) & ~((1<<i)-1)
        return saved,blockers,others
    def covers(p):
        for i in bits(dm&p):
            s,b,o = branch(i)
            if (p&b).bit_count()+(p&o).bit_count()>s:
                return False
        return True
    return covers,len(deferred)

def union(batch):
    u = 0
    for _,p,_ in batch:
        u |= p
    return u

# Prefer large shared certificates; split on failure, not on panel identity.
def bulk(batch,seed):
    P = union(batch)
    covers,nd = makepack(P,seed)
    if covers(P):
        rest = []
    else:
        rest = [x for x in batch if not covers(x[1])]
    print("packing: panels,union,root deferred,uncertified,seconds",
          len(batch),P.bit_count(),nd,len(rest),elapsed(),flush=True)
    return rest

residual = bulk(pools,130701) if pools else []
if residual and elapsed()<145:
    residual.sort(key=lambda x:(x[2],x[0]))
    rem = []
    for seq,batch in enumerate(np.array_split(np.arange(len(residual)),8)):
        sub = [residual[int(i)] for i in batch]
        rem.extend(bulk(sub,130702+seq) if sub and elapsed()<170 else sub)
    residual = rem
print("ARBITRARY SUBSETS: panels certified",stats["panels"]-len(residual),
      "unresolved",len(residual),"seconds",elapsed(),flush=True)

# For any remaining panels, settle the stated trace-selection experiment
# separately. A whole exact trace cannot be selected if even one member was
# already removed by the individual-loss sieve.
pos = [(q,sum(1<<i for i in q)) for k in (3,4,5) for q in combinations(range(5),k)]
tracehard = []
visited = 0
for pi,(panel,P,cap) in enumerate(residual):
    if elapsed()>267:
        tracehard.extend(x[0] for x in residual[pi:])
        break
    groups = []
    for q,s in pos:
        g = FULL
        for j,k in enumerate(panel):
            g &= co[k] if s>>j&1 else ~co[k]
        if g and not g&~P:
            groups.append((s,g,g.bit_count()))
    # Strip groups whose inclusion alone loses too many stars. Sampling
    # group members is conservative; compute full masks only if needed.
    while groups:
        cmask = 31
        for s,_,_ in groups:
            cmask &= s
        if cmask:
            groups = []
            break
        w = min(cap,sum(z for _,_,z in groups))
        gs = []
        for s,g,z in groups:
            a = b = 0
            x = g
            for j in range(min(z,14)):
                i = x.bit_length()-1 if j%2==0 else lowest(x)
                x ^= 1<<i
                a |= oa[i]
                b |= ob[i]
            if (a&b).bit_count()<w:
                gs.append((s,g,z))
        if len(gs)==len(groups):
            break
        groups = gs
    if not groups:
        continue
    exact = []
    for s,g,z in groups:
        a = b = 0
        for i in bits(g):
            a |= oa[i]
            b |= ob[i]
        exact.append((s,z,a,b))
    def screen(j,w,a,b,c):
        global visited
        if (a&b).bit_count()>=min(cap,w+sum(z for _,z,_,_ in exact[j:])):
            return True
        if j==len(exact):
            visited += 1
            return bool(c)
        s,z,x,y = exact[j]
        return screen(j+1,w+z,a|x,b|y,c&s) and screen(j+1,w,a,b,c)
    if not screen(0,0,0,0,31):
        tracehard.append(panel)
print("WHOLE TRACE SELECTIONS: panels certified",stats["panels"]-len(tracehard),
      "unresolved",len(tracehard),"first unresolved",[[ch[j] for j in p] for p in tracehard[:3]],
      "seconds",elapsed(),flush=True)
if residual:
    p,_,u = max(residual,key=lambda v:v[2])
    print("largest remaining arbitrary-subset outsider bound and panel",u,[ch[j] for j in p])
```
