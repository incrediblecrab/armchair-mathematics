```python
from functools import cache
from itertools import combinations
from collections import Counter, deque
from time import monotonic
import hashlib

n = 13
chords = [(a,b) for a in range(n) for b in range(a+2,n) if (a,b)!=(0,12)]
bit = {e:1<<j for j,e in enumerate(chords)}
def edge(a,b):
    return tuple(sorted((a%n,b%n)))
def bits(x):
    while x:
        v = x & -x
        yield v
        x ^= v
@cache
def triang(a,b):
    if b-a<=2:
        return (0,)
    return tuple(x|y|bit.get((a,k),0)|bit.get((k,b),0)
                 for k in range(a+1,b) for x in triang(a,k) for y in triang(k,b))
T = sorted(triang(0,12))
e0,e1 = (0,2),(1,3)
rot = {b:bit[edge(a+1,c+1)] for (a,c),b in bit.items()}
A = [t for t in T if t&bit[e0]]
B = [sum(rot[b] for b in bits(t)) for t in A]
O = [t for t in T if not t&(bit[e0]|bit[e1])]
m = len(A)
allm = (1<<m)-1
units = [1<<i for i in range(m)]
assert m==16796 and len(O)==25194 and set(B)=={t for t in T if t&bit[e1]}
def columns(V):
    c = dict.fromkeys(bit.values(),0)
    for i,t in enumerate(V):
        for b in bits(t):
            c[b] |= units[i]
    return c
def disj(t,c):
    h = 0
    for b in bits(t):
        h |= c[b]
    return allm ^ h
ca,cb = columns(A),columns(B)
oa = [disj(t,ca) for t in O]
ob = [disj(t,cb) for t in O]
ab = [disj(t,cb) for t in A]
hard = [(min(a.bit_count(),b.bit_count()),(a&b).bit_count()) for a,b in zip(oa,ob)]
print("actual disjoint degrees: no A-neighbor, no B-neighbor, no common rotation slot",
      sum(not a for a in oa),sum(not b for b in ob),sum(not (a&b) for a,b in zip(oa,ob)),flush=True)

# Certify a stronger statement than a bound on the full seed: partition A,B
# and an entire outsider pool into m cliques of the chord-disjointness graph.
# This certifies the bound simultaneously for EVERY subset of the pool.
def certify(pool, mode):
    if len(pool)>m:
        return False, ("too many",len(pool))
    freea = freeb = allm
    who = [-1]*m
    mate = [-1]*m
    back = [-1]*m
    def pick(x):
        return (x & -x).bit_length()-1 if mode==0 else x.bit_length()-1
    order = sorted(pool,key=lambda i:(hard[i],i) if mode==0 else (hard[i][1],hard[i][0],-i))
    for j,i in enumerate(order):
        pa = oa[i]&freea
        pb = ob[i]&freeb
        same = pa&pb
        if same:
            u = v = pick(same)
        else:
            for _ in range(120):
                if not pa:
                    return False,("triple",j,i)
                u = pick(pa)
                choices = ab[u]&pb
                if choices:
                    v = pick(choices)
                    break
                pa ^= units[u]
            else:
                return False,("triple search limit",j,i)
        freea ^= units[u]
        freeb ^= units[v]
        who[u],mate[u],back[v] = i,v,u
    rows = [ab[u] if i<0 else ab[u]&ob[i] for u,i in enumerate(who)]
    loose = []
    for z in bits(freea):
        u = z.bit_length()-1
        opt = rows[u]&freeb
        if opt:
            v = u if opt&z else pick(opt)
            mate[u],back[v] = v,u
            freeb ^= units[v]
        else:
            loose.append(u)
    for j,root in enumerate(loose):
        q = deque([root])
        unseen = allm
        pred = {}
        while q:
            u = q.popleft()
            new = rows[u]&unseen
            end = new&freeb
            if end:
                v = pick(end)
                freeb ^= units[v]
                while True:
                    old = mate[u]
                    mate[u],back[v] = v,u
                    if old<0:
                        break
                    v,u = old,pred[old]
                break
            unseen ^= new
            for z in bits(new):
                v = z.bit_length()-1
                pred[v] = u
                q.append(back[v])
        else:
            return False,("B matching",len(loose)-j)
    assert not freeb and set(mate)==set(range(m))
    assert sorted(i for i in who if i>=0)==sorted(pool)
    assert all(not A[u]&B[v] and (i<0 or not O[i]&(A[u]|B[v]))
               for u,(i,v) in enumerate(zip(who,mate)))
    h = hashlib.sha256()
    for i,v in zip(who,mate):
        h.update((i+1).to_bytes(2,"little")+v.to_bytes(2,"little"))
    return True,h.hexdigest()[:20]

base = ((2,4),(3,5),(5,8),(8,10),(10,12))
def pool_for(p,k):
    mask = sum(bit[e] for e in p)
    return frozenset(i for i,t in enumerate(O) if (t&mask).bit_count()>=k)
start = monotonic()
certs = []
def attempt(label,pool,verbose=True):
    for name,p in certs:
        if pool<=p:
            if verbose:
                print(label,len(pool),"included in",name,flush=True)
            return True
    for mode in (0,1):
        ok,result = certify(pool,mode)
        if ok:
            certs.append((label,pool))
            if verbose:
                print(label,len(pool),"partition verified",mode,result,flush=True)
            return True
    if verbose:
        print(label,len(pool),"packing unresolved",result,flush=True)
    return False

attempt("base majority",pool_for(base,3))
# This superset covers ALL one-chord replacements and all their trace subsets.
attempt("base at least two",pool_for(base,2))
for j in range(5):
    attempt("two of remaining four, omit "+str(base[j]),pool_for(base[:j]+base[j+1:],2))

panels = {base}
for j in range(5):
    for e in set(chords)-set(base)-{e0,e1}:
        panels.add(tuple(sorted(base[:j]+base[j+1:]+(e,))))
for sign in (-1,1):
    for shift in range(n):
        panels.add(tuple(sorted(edge(sign*a+shift,sign*b+shift) for a,b in base)))
counts = Counter()
for p in sorted(panels):
    s = pool_for(p,3)
    counts["checked"] += 1
    if any(s<=pool for _,pool in certs):
        counts["covered by earlier partition"] += 1
    elif monotonic()-start<180 and attempt(str(p),s,False):
        counts["new partition"] += 1
    else:
        counts["unresolved"] += 1
print("315-panel arbitrary outsider subsets:",dict(counts),flush=True)

# Common-chord seeds with arbitrary further filtering by ears, counts, etc.
# Resolve an entire filter space at once whenever the unfiltered pool packs.
singles = Counter()
failed = []
for e in chords:
    if e in (e0,e1):
        continue
    s = pool_for((e,),1)
    if monotonic()-start>=235:
        singles["time-deferred"] += 1
    elif attempt("common "+str(e),s,False):
        singles["verified"] += 1
    else:
        singles["unresolved"] += 1
        failed.append(e)
print("common-chord arbitrary filters:",dict(singles),"unresolved",failed,flush=True)

def apex(k):
    z = bit[edge(1,k)]|bit[edge(2,k)]
    return frozenset(i for i,t in enumerate(O) if t&z==z)
ap = {k:apex(k) for k in (4,5,11,12)}
for k in (4,3,2,1):
    for q in combinations(ap,k):
        if monotonic()-start<265:
            attempt("apices "+str(q),frozenset.union(*(ap[j] for j in q)))
print("elapsed",round(monotonic()-start,1),flush=True)
```
