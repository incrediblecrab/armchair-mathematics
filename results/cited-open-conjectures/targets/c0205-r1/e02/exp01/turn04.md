```python
from itertools import combinations
from functools import lru_cache
from collections import Counter
import time
t0=time.monotonic()
skeletons=[
(1,3,6,8,24,48),
(2,2,6,8,24,48),(2,4,6,8,24,48),(0,1,7,8,24,48),(0,3,5,8,24,48),
(1,2,6,8,24,48),(1,2,14,16,16,48),(1,2,14,16,32,48),(1,6,10,16,16,48),
(1,6,10,16,32,48),(3,4,4,8,24,48),(3,4,12,16,16,48),(3,4,12,16,32,48),
(3,4,4,4,8,56),(3,4,4,4,24,40),(1,1,14,16,16,48),(1,1,14,16,32,48),
(1,1,2,6,8,56),(1,1,2,6,24,40),(7,8,24,32,32,32),(1,3,4,12,16,48)]
ALL=4095; X=63; Y=4032
vs=[tuple(i for i in range(12) if m>>i&1) for m in range(4096)]
pc=int.bit_count
SEPS=[sum(1<<i for i in p) for p in combinations(range(12),2)]
def choices(rows):
    E=[(i+6,j) for i in range(6) for j in vs[rows[i]]]
    deg=Counter(v for e in E for v in e)
    # Allowed side sizes; solve on each connected tree by enumerating its edge loads.
    limits={}; unseen=set(E)
    while unseen:
        es=[min(unseen)]; unseen.remove(es[0])
        for e in es:
            add=sorted(g for g in unseen if set(g)&set(e))
            es.extend(add); unseen.difference_update(add)
        loads=Counter(); opts=[set() for _ in es]
        def assign(k,seq):
            if k==len(es):
                for o,v in zip(opts,seq): o.add(v+1)
                return
            i,j=es[k]
            for a in range(1,8):
                if loads[i]+8-a>7-int(deg[i]==1) or loads[j]+a>7-int(deg[j]==1): continue
                loads[i]+=8-a; loads[j]+=a
                assign(k+1,seq+[a])
                loads[i]-=8-a; loads[j]-=a
        assign(0,[])
        limits.update(zip(es,opts))
    D={}; possible=[(ALL^(1<<i)) if i<6 else ((Y^(1<<i))|rows[i-6]) for i in range(12)]
    pred=[sum(1<<i for i in range(12) if possible[i]>>j&1) for j in range(12)]
    assert len(E) in (9,10)
    for u,v in E:
        U=1<<u; V=1<<v
        options=[]
        for l in range(ALL+1):
            if not l&U or l&V or pc(l) not in limits[u,v]: continue
            for s in SEPS:
                if s&(l|V): continue
                r=ALL^l^s
                # No other fixed heavy crossing.
                if any((rows[i-6]&r)!=(V if i==u else 0) for i in vs[l&Y]): continue
                # Each side member must attain its minimum own degree.
                if any(pc(possible[i]&(l|s))+(i==u)<3+(i>=6) for i in vs[l]): continue
                if any(pc(pred[j]&(r|s))+(j==v)<3+(j<6) for j in vs[r]): continue
                # External neighbors of L-u / external predecessors of R-v.
                if any(not (pred[j]&(l^U)) for j in vs[s|U]): continue
                if any(not (possible[i]&(r^V)) for i in vs[s|V]): continue
                options.append((l,r))
        D[u,v]=options
    return E,D

def pack(E,D):
    # For each common endpoint, find all projected sides that occur in a
    # pairwise disjoint tuple. Repeat to a fixed point across endpoints.
    while all(D.values()):
        old=sum(map(len,D.values()))
        for v in range(12):
            es=[e for e in E if v in e]
            if len(es)<2: continue
            idx=0 if v<6 else 1
            es.sort(key=lambda e:len(D[e]))
            sets=[sorted({p[idx] for p in D[e]}) for e in es]
            @lru_cache(None)
            def viable(k,used):
                if k==len(es): return True
                return any(not (a&used) and viable(k+1,used|a) for a in sets[k])
            good=[set() for e in es]
            @lru_cache(None)
            def collect(k,used):
                if k==len(es): return
                for a in sets[k]:
                    if not a&used and viable(k+1,a|used):
                        good[k].add(a); collect(k+1,a|used)
            collect(0,0)
            for e,ok in zip(es,good):
                D[e]=[p for p in D[e] if p[idx] in ok]
        if sum(map(len,D.values()))==old: break
    return all(D.values())
surv=[]
for i,rs in enumerate(skeletons):
    E,D=choices(rs)
    before=tuple(map(len,D.values()))
    kept=pack(E,D)
    print(i,rs,'raw',min(before),sum(before),'packed',min(map(len,D.values())),sum(map(len,D.values())),
          'empty edge',next((e for e in E if not D[e]),None),flush=True)
    if kept: surv.append(i)
print("still admitting locally consistent heavy witnesses:",surv,"elapsed",round(time.monotonic()-t0,2))
```
