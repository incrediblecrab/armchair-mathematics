```python
import itertools as I
import time
from collections import Counter
from functools import lru_cache
import numpy as np

start = time.monotonic()
cycle = (34, 5, 10, 20, 40, 17)
def bits(s):
    while s:
        b = s & -s
        yield b.bit_length()-1
        s ^= b
def extend(g,m):
    return tuple(s | (((m>>i)&1)<<len(g)) for i,s in enumerate(g)) + (m,)

p = {e:i for i,e in enumerate(I.combinations(range(6),2))}
bad = np.zeros(32768, dtype=bool)
for order in I.permutations(range(6)):
    bad[sum(1<<p[tuple(sorted(e))] for e in zip(order,order[1:]))] = True
assert bad.sum() == 360
def old(g,vs):
    return sum(1<<p[i,j] for i,j in I.combinations(range(len(vs)),2)
               if g[vs[i]] >> vs[j] & 1)
def attach(ms,vs,i):
    return sum(((ms>>u)&1)<<p[j,i] for j,u in enumerate(vs))

@lru_cache(maxsize=2048)
def types(g):
    ms = np.arange(1<<len(g),dtype=np.int32)
    keep = np.ones(len(ms),bool)
    for vs in I.combinations(range(len(g)),5):
        keep &= ~bad[old(g,vs) | attach(ms,vs,5)]
    return tuple(map(int,ms[keep]))

dom = types(cycle)
X = tuple(m for m in dom if m&14 == 2)
Y = tuple(m for m in dom if m&14 == 8)
exc = set(X+Y)
assert all(m&49 for m in exc)
other = sum(1<<m for m in dom if m not in exc)

@lru_cache(maxsize=96)
def geometry(g):
    k = len(g)
    ms = np.array(types(g),dtype=np.int32)
    edge = np.ones((len(ms),len(ms)),bool)
    for vs in I.combinations(range(k),4):
        t = old(g,vs) | (1<<p[4,5])
        edge &= ~bad[t | attach(ms,vs,4)[:,None] | attach(ms,vs,5)[None,:]]
    enc = [0]*64
    nb = [s|(1<<i) for i,s in enumerate(g)]
    packed = np.packbits(edge,axis=1,bitorder="little")
    for j,m in enumerate(map(int,ms)):
        b = 1<<(k+j)
        enc[m&63] |= b
        for i in bits(m): nb[i] |= b
        nb.append(m | b | (int.from_bytes(packed[j].tobytes(),"little")<<k))
    cs = list(I.combinations_with_replacement(range(k),3))
    ix = {c:i for i,c in enumerate(cs)}
    moves = [tuple(sorted({ix[tuple(sorted(t))] for t in I.product(*(
                  bits(g[u]|1<<u) for u in c))})) for c in cs]
    safe = [((1<<len(nb))-1) & ~(nb[i]|nb[j]|nb[l]) for i,j,l in cs]
    tables=[]
    for base in range(0,len(nb),8):
        tab=[0]*256
        for z in range(1,256):
            j=base+(z&-z).bit_length()-1
            tab[z]=tab[z&(z-1)] | (nb[j] if j<len(nb) else 0)
        tables.append(tab)
    return enc, moves, safe, tables, ix[1,2,3]

@lru_cache(maxsize=30000)
def survives(g,remain,neutral,d):
    enc,moves,safe,tabs,root = geometry(g)
    allow=(1<<len(g))-1
    support=neutral | sum(1<<m for m in set(remain))
    for m in bits(support):allow |= enc[m]
    W=[s&allow for s in safe]
    for j in range(1,d+1):
        dil={}
        for w in set(W):
            z=w; u=0
            for tab in tabs:
                u |= tab[z&255]
                z >>= 8
                if not z:break
            dil[w]=u
        R=[dil[w] for w in W]
        if not (W[root]&32 and all(R[i]&32 for i in moves[root])):return False
        if j==d:return True
        V=[]
        for w,ds in zip(W,moves):
            for i in ds:
                w &= R[i]
                if not w:break
            V.append(w)
        W=V

def drop(t,m):
    i=t.index(m)
    return t[:i]+t[i+1:]
def children(g,m):
    return tuple(extend(g,q) for q in types(g) if q&63==m)

# An explicit branching certificate. Name an exclusive vertex of known
# type; branch over ALL of its legal adjacencies to the already named
# graph. The named order may depend on the previously exposed edges.
# No order bound, degree bound, outside-type compatibility, gateway
# condition, or common zero-mask witness is used.
class Budget(Exception):pass
def checktime():
    if time.monotonic()-start>252:raise Budget
def tree(g,rem,neutral,d,stats,leaves):
    checktime()
    if not survives(g,rem,neutral,d):
        stats["clear",len(g)-6]+=1
        return
    if not rem:
        leaves.append((g,neutral))
        return
    def score(m):
        return (len(children(g,m)),rem.count(m),m not in (41,18,50,9),m)
    m=min(set(rem),key=score)
    ch=children(g,m)
    stats["branch",len(g)-6]+=1
    if not ch:stats["incompatible",len(g)-6]+=1
    for q in ch:tree(q,drop(rem,m),neutral,d,stats,leaves)

# After all five exclusives are named, a neutral cycle type is either
# absent or has an actual representative. First strip types whose every
# possible representative graph clears. If a single type is forced and
# few realizations remain, name it and branch on those realizations.
def neutral_proof(g,s,d,level,stats):
    checktime()
    if not survives(g,(),s,d):return True
    priority=(42,36,11,27,43,60,37,52,10,26,38,44,0)
    candidates=sorted(bits(s),key=lambda m:(m not in priority,
                         priority.index(m) if m in priority else m))
    for m in candidates:
        if not children(g,m):
            s ^= 1<<m
    if not survives(g,(),s,d):return True
    if level==0:return False
    # Prefer presence/absence splits in which absence alone clears.
    cand=list(bits(s))
    forced=[m for m in cand if not survives(g,(),s^(1<<m),d)]
    for m in sorted(forced,key=lambda m:len(children(g,m)))[:3]:
        qs=children(g,m)
        if all(neutral_proof(q,s,d,level-1,stats) for q in qs):
            stats["forced",m]+=1
            return True
    for m in candidates:
        if not s>>m&1:continue
        qs=children(g,m)
        if len(qs)>8:continue
        checktime()
        if all(not survives(q,(),s,d) for q in qs):
            stats["strip",m]+=1
            s ^= 1<<m
            if not survives(g,(),s,d):return True
    return False

for sx,sy in ((5,2),(4,3)):
    multis=[tuple(sorted(a+b)) for a,b in I.product(
        I.combinations_with_replacement(X,sx-1),I.combinations_with_replacement(Y,sy-1))]
    cleared=Counter(); hard=[]
    for m in multis:
        if not survives(cycle,m,other,3):
            cleared[0]+=1
        elif any(all(not survives(q,drop(m,a),other,3) for q in children(cycle,a))
                 for a in set(m)):
            cleared[1]+=1
        else:hard.append(m)
    print("split",sx,sy,"root / single-exclusive certificate counts",dict(cleared),
          "hard",len(hard),flush=True)
    stats=Counter(); resolved=0; unresolved=[]; done=0
    try:
        for m in hard:
            leaves=[]
            tree(cycle,m,other,3,stats,leaves)
            failed=[]
            for g,s in leaves:
                if not neutral_proof(g,s,3,1,stats):failed.append(g)
            if not failed:resolved+=1
            else:unresolved.extend((m,g) for g in failed)
            done+=1
            print("  exact multiset",m,"full-exclusive leaves",len(leaves),
                  "not cleared",len(failed),"elapsed",round(time.monotonic()-start,2),flush=True)
    except Budget:
        print("  time quota; unfinished multiset is not counted",flush=True)
    print("tree certificate",sx,sy,"extra multisets cleared",resolved,"of",len(hard),
          "trees completed",done,"node counts",sorted(stats.items()),
          "first unresolved named diagrams",
          [(m,[a&((1<<i)-1) for i,a in enumerate(g)]) for m,g in unresolved[:2]],flush=True)
    if time.monotonic()-start<245:
        stage=Counter()
        for m in multis:
            if not survives(cycle,m,other,2):stage[0]+=1
            elif any(all(not survives(q,drop(m,a),other,2) for q in children(cycle,a))
                     for a in set(m)):stage[1]+=1
            else:stage["not cleared"]+=1
        print("W2, exact multiplicity but unrestricted remaining types:",sx,sy,dict(stage),flush=True)
```
