```python
from functools import cache
from collections import deque, Counter
from itertools import combinations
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
assert all(not a&b for a,b in zip(A,B))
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
        assert bool(aa)==bool(bb)
        dom[i] = aa,bb
bad = {i for i,(a,b) in dom.items() if not a}
fans = {sum(b for e,b in bit.items() if v in e) for v in range(4,13)}
assert {O[i] for i in bad}==fans
print("The nine outsiders in no disjoint triple are exactly the fans at 4,...,12.",flush=True)
hard = []
for i in range(len(O)):
    a,b = dom.get(i,(oa[i],ob[i]))
    hard.append((min(a.bit_count(),b.bit_count()),(a&b).bit_count(),i))

# Build m pairwise-disjoint-chord classes, one A and one B in each.
# A difficult outsider is deferred rather than causing the whole test to fail.
def pack(P):
    fa = fb = U
    who = [-1]*m
    mate = [-1]*m
    back = [-1]*m
    D = []
    for i in sorted(P,key=hard.__getitem__):
        a,b = dom.get(i,(oa[i],ob[i]))
        a,b = a&fa,b&fb
        common = a&b
        if common:
            u = v = ix(common & -common)
        else:
            if not a or not b:
                D.append(i)
                continue
            rev = a.bit_count()>b.bit_count()
            cand,opp,adj = (b,a,ba) if rev else (a,b,ab)
            for trial,z in enumerate(bits(cand)):
                opts = adj[ix(z)]&opp
                if opts:
                    u,v = ix(z),ix(opts&-opts)
                    if rev:
                        u,v = v,u
                    break
                if trial==95:
                    D.append(i)
                    break
            else:
                D.append(i)
                continue
            if D and D[-1]==i:
                continue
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
    repairs = 0
    for root in loose:
        todo,seen,pred = deque([root]),U,{}
        found = False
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
                found = True
                break
            seen ^= new
            for z in bits(new):
                v = ix(z)
                pred[v] = u
                todo.append(back[v])
        if not found:
            # Follow the known rotation matching to a free B. Release only
            # outsiders whose rows would cease to be disjoint triples.
            u = root
            while u>=0:
                v = u
                w = back[v]
                if not rows[u]&unit[v]:
                    assert who[u]>=0
                    D.append(who[u])
                    who[u] = -1
                    rows[u] = ab[u]
                    repairs += 1
                back[v],mate[u] = u,v
                if w<0:
                    fb ^= unit[v]
                u = w
    assert not fb and set(mate)==set(range(m))
    assert sorted(D+[i for i in who if i>=0])==sorted(P)
    assert all(not A[u]&B[v] and (i<0 or not O[i]&(A[u]|B[v]))
               for u,(i,v) in enumerate(zip(who,mate)))
    return who,mate,D,repairs

# If an intersecting family uses a deferred outsider h, retain in each
# class only vertices meeting h. Count empty classes and merge disjoint
# singleton classes. Each verified merge pays for another deferred vertex.
def check(P):
    who,mate,D,repairs = pack(P)
    remaining = set(D)
    branch_fail = []
    worst = 0
    for h in sorted(D,key=hard.__getitem__):
        remaining.remove(h)
        t = O[h]
        needed = 1+sum(bool(O[i]&t) for i in remaining)
        empty = 0
        singlesA = []
        singlesB = 0
        for u,(v,i) in enumerate(zip(mate,who)):
            if i>=0 and O[i]&t:
                continue
            a,b = A[u]&t,B[v]&t
            if not a and not b:
                empty += 1
            elif a and not b:
                singlesA.append(u)
            elif b and not a:
                singlesB |= unit[v]
        saved = empty
        for u in singlesA:
            if saved>=needed:
                break
            opts = ab[u]&singlesB
            if opts:
                z = opts&-opts
                assert not A[u]&B[ix(z)]
                singlesB ^= z
                saved += 1
        worst = max(worst,needed-saved)
        if saved<needed:
            branch_fail.append((h,needed-saved))
    return not branch_fail,(len(D),repairs,len(branch_fail),worst,branch_fail[:3])

base = ((2,4),(3,5),(5,8),(8,10),(10,12))
def panel(p,k):
    z = sum(bit[e] for e in p)
    return frozenset(i for i,t in enumerate(O) if (t&z).bit_count()>=k)
def apex(k):
    z = bit[1,k]|bit[2,k]
    return frozenset(i for i,t in enumerate(O) if t&z==z)
ap = {k:apex(k) for k in (4,5,11,12)}
cert = []
def attempt(label,P,verbose=True):
    if any(P<=q for _,q in cert):
        return True
    ok,info = check(P)
    if ok:
        cert.append((label,P))
    if verbose:
        print(label,len(P),"certified" if ok else "unresolved",
              "(deferred,rotation repairs,unresolved branches,max upper excess,examples)",info,
              "sec",round(monotonic()-start,1),flush=True)
    return ok

attempt("base >=2",panel(base,2))
for j in range(5):
    attempt(">=2 omit "+str(base[j]),panel(base[:j]+base[j+1:],2))
attempt("base majority",panel(base,3))
attempt("apex 4,5,11,12",frozenset.union(*ap.values()))
for k in (3,2,1):
    for q in combinations(ap,k):
        if monotonic()-start<140:
            attempt("apices "+str(q),frozenset.union(*(ap[j] for j in q)))
panels = {base}
for j in range(5):
    for e in set(ch)-set(base)-{(0,2),(1,3)}:
        panels.add(tuple(sorted(base[:j]+base[j+1:]+(e,))))
for sign in (-1,1):
    for shift in range(13):
        panels.add(tuple(sorted(tuple(sorted(((sign*a+shift)%13,(sign*b+shift)%13))) for a,b in base)))
pc = Counter()
for p in sorted(panels):
    P = panel(p,3)
    if any(P<=q for _,q in cert):
        pc["covered"] += 1
    elif monotonic()-start<180:
        pc["new" if attempt(str(p),P,False) else "unresolved"] += 1
    else:
        pc["time-deferred"] += 1
print("arbitrary subsets, 315 panels:",dict(pc),flush=True)

# Reflection v -> 3-v swaps the paired ear stars, preserving the bound.
def reflect(e):
    return tuple(sorted((3-v)%13 for v in e))
sing = []
for e in ch:
    if e in ((0,2),(1,3)) or e>reflect(e):
        continue
    if monotonic()-start>265:
        print("stopping common-chord loop before",e,flush=True)
        break
    if attempt("common "+str(e),panel((e,),1)):
        sing.extend({e,reflect(e)})
print("certified common chords, including reflected and empty pools:",len(sing),sorted(sing),flush=True)
```
