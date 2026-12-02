```python
# Close the two unresolved core types from turn 10 at |H| >= 113.
# Given the exceptional core, branch on actual missing trace cells, not
# individual four-set deletions. The other deletions are bounded exactly
# as a cardinality-constrained linear objective for singleton cells.
from itertools import combinations
from collections import Counter

V = 511
weights = (252,224,189,144,84)
layer = [x for x in range(512) if x.bit_count()==4]
bit = {x:1<<j for j,x in enumerate(layer)}
full = (1<<126)-1
xs = [x for x in range(512) if x.bit_count()<=4]
cells = {}
for x in xs:
    cc = {}
    for z in layer:
        cc[z&x] = cc.get(z&x,0) | bit[z]
    cells[x] = cc

def certify(core,D=13):
    F = sum(bit[x] for x in layer if any(x&a==x for a in core))
    L = full^F
    d0 = F.bit_count()-len(core)
    T = D-d0
    assert T>=0
    # A counted X needs a strict upper witness; it therefore belongs to F,
    # regardless of how many compatible rank-four masks are later deleted.
    bmax = sum(bool(F&bit[x]) and (V^x) not in core for x in layer)
    zero = 0
    events = Counter()
    for x in xs:
        supplied = {x&a for a in core}
        needs = [m&L for t,m in cells[x].items() if t not in supplied]
        assert len(cells[x]) == 1<<x.bit_count()
        if 0 in needs:
            zero += weights[x.bit_count()]
            continue
        # Each lost shattered set costs its weight once. Charging all
        # vanished cells is an upper bound; identical events can be merged.
        for m in set(needs):
            if m.bit_count()<=T:
                events[m] += weights[x.bit_count()]
    small = {m:w for m,w in events.items() if m.bit_count()==1}
    large = sorted((m,w) for m,w in events.items() if m.bit_count()>1)
    singles = sorted(small,key=small.get,reverse=True)
    nodes = leaves = 0
    best = [-10**9]*(T+1)
    # For any deletion set D', take Z to be the union of ALL its vanished
    # nonsingleton events. Only one state per distinct such union is needed.
    reachable={0}
    frontier={0}
    while frontier:
        nxt=set()
        for z in frontier:
            for m,_ in large:
                v=z|m
                if v not in reachable and v.bit_count()<=T:
                    nxt.add(v)
        reachable.update(nxt)
        frontier=nxt
    for z in reachable:
        nodes+=1
        k=z.bit_count()
        loss=zero+sum(w for m,w in large if z&m==m)+sum(w for m,w in small.items() if z&m)
        pref=[0]
        for m in singles:
            if not z&m and len(pref)<=T-k:
                pref.append(pref[-1]+small[m])
        for t in range(k,T+1):
            bound=42*bmax-252*(d0+t)+loss+pref[min(t-k,len(pref)-1)]
            best[t]=max(best[t],bound)
    print("core",core,"shadow size",F.bit_count(),"b ceiling",bmax,
          "nonsingleton events",len(large),"reachable unions",nodes,
          "upper scores by |H|",{126-d0-t:w for t,w in enumerate(best)},flush=True)
    return {126-d0-t:w for t,w in enumerate(best)}

# At D=13 a one- or two-upper/no-lower core can contain only five-sets:
# a six-set alone forbids 15 four-sets; with a second incomparable five-set
# their shadows have at most one common four-set, so their union has >=19.
# Two five-sets intersect in 1,2,3,4 points; permuting coordinates is exact.
ans={}
for core in [(31,)]+[(31,((1<<c)-1)|(((1<<(5-c))-1)<<5)) for c in range(1,5)]:
    for size,ub in certify(core).items():
        ans[size]=max(ans.get(size,-10**9),ub)
print("remaining two core types: worst upper bounds",sorted(ans.items(),reverse=True))
print("closed through size 113 inclusive:",all(v<=0 for v in ans.values()))
```
