```python
from functools import cache
from collections import Counter, deque
from random import Random
from time import monotonic

start = monotonic()
rng = Random(130212)
ch = [(a,b) for a in range(13) for b in range(a+2,13) if (a,b)!=(0,12)]
bit = {e:1<<j for j,e in enumerate(ch)}
def bits(x):
    while x:
        z = x & -x
        yield z
        x ^= z
def ix(x):
    return x.bit_length()-1
@cache
def tri(a,b):
    if b-a<=2:
        return (0,)
    return tuple(x|y|bit.get((a,k),0)|bit.get((k,b),0)
                 for k in range(a+1,b) for x in tri(a,k) for y in tri(k,b))
T = sorted(tri(0,12))
ea,eb = bit[0,2],bit[1,3]
rot = {b:bit[tuple(sorted(((a+1)%13,(c+1)%13)))] for (a,c),b in bit.items()}
A = [t for t in T if t&ea]
rng.shuffle(A)
B = [sum(rot[z] for z in bits(t)) for t in A]
O = [t for t in T if not t&(ea|eb)]
m = len(A)
U = (1<<m)-1
unit = [1<<j for j in range(m)]
assert m==16796 and len(O)==25194 and set(B)=={t for t in T if t&eb}
def cols(V):
    c = dict.fromkeys(bit.values(),0)
    for j,t in enumerate(V):
        for z in bits(t):
            c[z] |= unit[j]
    return c
def disj(t,c):
    h = 0
    for z in bits(t):
        h |= c[z]
    return U^h
ca,cb = cols(A),cols(B)
oa = [disj(t,ca) for t in O]
ob = [disj(t,cb) for t in O]
ab = [disj(t,cb) for t in A]
ba = [disj(t,ca) for t in B]
dom = {}
for i,(a,b) in enumerate(zip(oa,ob)):
    if not a&b:
        aa = sum(z for z in bits(a) if ab[ix(z)]&b)
        bb = sum(z for z in bits(b) if ba[ix(z)]&a)
        dom[i] = aa,bb
hard = []
for i in range(len(O)):
    a,b = dom.get(i,(oa[i],ob[i]))
    hard.append((min(a.bit_count(),b.bit_count()),(a&b).bit_count(),i))

# Recover a small set D: without D, all three stars fit in m disjointness cliques.
def root(P):
    fa = fb = U
    who,mate,back = ([-1]*m for _ in range(3))
    D = []
    for i in sorted(P,key=hard.__getitem__):
        a,b = dom.get(i,(oa[i],ob[i]))
        a,b = a&fa,b&fb
        common = a&b
        if common:
            u = v = ix(common & -common)
        else:
            rev = a.bit_count()>b.bit_count()
            cand,opp,adj = (b,a,ba) if rev else (a,b,ab)
            pair = None
            for trial,z in enumerate(bits(cand)):
                opts = adj[ix(z)]&opp
                if opts:
                    pair = ix(z),ix(opts&-opts)
                    break
                if trial==95:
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
    for z in bits(fa):
        u = ix(z)
        opts = rows[u]&fb
        if opts:
            v = u if z&opts else ix(opts&-opts)
            mate[u],back[v] = v,u
            fb ^= unit[v]
        else:
            loose.append(u)
    for rootrow in loose:
        todo,seen,pred = deque([rootrow]),U,{}
        while todo:
            u = todo.popleft()
            new = rows[u]&seen
            end = new&fb
            if end:
                v = ix(end&-end)
                fb ^= unit[v]
                while True:
                    old = mate[u]
                    mate[u],back[v] = v,u
                    if old<0:
                        break
                    v,u = old,pred[old]
                break
            seen ^= new
            for z in bits(new):
                v = ix(z)
                pred[v] = u
                todo.append(back[v])
        else:
            u = rootrow
            while u>=0:
                v = u
                w = back[v]
                if not rows[u]&unit[v]:
                    D.append(who[u])
                    who[u] = -1
                    rows[u] = ab[u]
                back[v],mate[u] = u,v
                if w<0:
                    fb ^= unit[v]
                u = w
    assert not fb and set(mate)==set(range(m))
    assert sorted(D+[i for i in who if i>=0])==sorted(P)
    assert all(not A[u]&B[v] and (i<0 or not O[i]&(A[u]|B[v]))
               for u,(i,v) in enumerate(zip(who,mate)))
    return sorted(D,key=hard.__getitem__)

# Under a branch H, anchor the classes on the THIRD star, not on the
# original rotation pairs. A forbidden anchor becomes a genuinely empty slot.
def seat(vertices,rows,priority):
    order = sorted(range(len(vertices)),key=lambda i:rows[i].bit_count())
    free = U
    owner = [-1]*m
    todo = []
    for i in order:
        opts = rows[i]&free
        if not opts:
            todo.append(i)
            continue
        p = opts&priority or opts
        z = p&-p
        owner[ix(z)] = i
        free ^= z
    left = []
    for i in todo:
        # Valid partial matchings suffice. No upper bound depends on finding
        # an augmenting path when this bounded search fails.
        q,seen,pred = deque([i]),U,{}
        done = False
        for _ in range(100):
            if not q:
                break
            j = q.popleft()
            new = rows[j]&seen
            end = new&free
            if end:
                z = end&-end
                free ^= z
                v = ix(z)
                while j!=i:
                    owner[v] = j
                    j,v = pred[j]
                owner[v] = i
                done = True
                break
            seen ^= new
            for z in bits(new):
                v = ix(z)
                jj = owner[v]
                assert jj>=0
                pred[jj] = j,v
                q.append(jj)
                if len(q)>=100:
                    break
        if not done:
            left.append(vertices[i])
    assigned = [0 if i<0 else vertices[i] for i in owner]
    assert set(assigned)-{0} == set(vertices)-set(left)
    assert len(assigned)-assigned.count(0)+len(left)==len(vertices)
    return assigned,left

for e in ((0,11),(4,6),(7,9),(1,12)):
    ec = bit[e]
    C = [t for t in T if t&ec]
    assert len(C)==m
    rng.shuffle(C)
    cc = cols(C)
    X = [t for t in A if not t&ec]
    Z = [t for t in B if not t&ec]
    ds = {t:disj(t,cc) for t in X+Z}
    D = root([i for i,t in enumerate(O) if t&ec])
    counter = Counter()
    unresolved = []
    def branch(H,forbid,depth=0):
        if monotonic()-start>273:
            return False
        keep = lambda t: t not in forbid and all(t&h for h in H)
        live = [t if keep(t) else 0 for t in C]
        empty = sum(unit[j] for j,t in enumerate(live) if not t)
        groups = [[t for t in g if keep(t)] for g in (X,Z)]
        best = None
        for s in (int(len(groups[1])>len(groups[0])),int(len(groups[1])<=len(groups[0]))):
            g,h = groups[s],groups[1-s]
            p = sum(unit[j] for j,t in enumerate(live) if t&(ea if s else eb))
            assigned,miss1 = seat(g,[ds[t]|empty for t in g],p)
            ac = cols(assigned)
            assigned2,miss2 = seat(h,[(ds[t]|empty)&disj(t,ac) for t in h],0)
            assert all(not ((a&b)|(b&c)|(a&c)) for a,b,c in zip(live,assigned,assigned2))
            miss = miss1+miss2
            occupied = sum(bool(a|b|c) for a,b,c in zip(live,assigned,assigned2))
            if occupied+len(miss)<=m:
                counter["partition leaves"] += 1
                return True
            if best is None or len(miss)<len(best):
                best = miss
        counter["largest deferred"] = max(counter["largest deferred"],len(best))
        if depth>=3 or len(best)>80:
            return False
        counter["split nodes"] += 1
        skip = forbid.copy()
        for t in best:
            if not branch(H+(t,),skip,depth+1):
                return False
            skip.add(t)
        return True
    skip = set()
    for pos,i in enumerate(D):
        if monotonic()-start>273 or not branch((O[i],),skip):
            unresolved.append(i)
        skip.add(O[i])
    print("third chord",e,"root deferred",len(D),"proved branches",len(D)-len(unresolved),
          "unresolved",unresolved,"stats",dict(counter),"sec",round(monotonic()-start,1),flush=True)
    if monotonic()-start>273:
        break
```
