```python
from collections import Counter
from random import Random
import numpy as np
from scipy.optimize import linear_sum_assignment as lsa

n = 22
V = range(n)
E = [(i,j) for i in V for j in V
     if ((i<4) != (j<4)) or 4 <= i < j <= i+6]
allE = frozenset(range(len(E)))
diag = np.eye(n, dtype=bool)

def critical(B, r, c, i, j):
    if r[i] == 5 or c[j] == 5:
        return True
    a = 46-r[i]-c[j]
    if a < 19:
        return False
    H = B[~B[:,j]][:,~B[i]]
    u,v = lsa(H, maximize=True)
    return a-int(H[u,v].sum()) >= 19

def reduce_graph(order):
    B = diag.copy()
    r, c = [1]*n, [1]*n
    for e in order:
        i,j = E[e]
        B[i,j] = True
        r[i] += 1
        c[j] += 1
    keep = []
    for e in order:
        i,j = E[e]
        if critical(B,r,c,i,j):
            keep.append(e)
        else:
            B[i,j] = False
            r[i] -= 1
            c[j] -= 1
    forced = tuple(h for h in range(4) if not critical(B,r,c,h,h))
    low = np.equal(r,5)[:,None] & np.equal(c,5)[None,:]
    C = np.where(B,low,64)
    for h in forced:
        C[h,:] = 64
        C[h,h] = int(low[h,h])
    u,p = lsa(C)
    p = tuple(map(int,p))
    cost = int(C[u,p].sum())
    assert cost <= int(low.trace())
    highs = sum(x>5 for x in r+c)
    return (cost, -highs, -len(keep)), frozenset(keep), p, forced, tuple(r), tuple(c), int(low.trace())

def show(g):
    key, keep, p, f, r, c, orig = g
    masks = [0]*n
    for e in keep:
        i,j = E[e]
        masks[i] |= 1<<j
    return dict(cost=key[0],original=orig,high_sides=-key[1],arcs=len(keep),
                forced=f,matching=p,outmasks=masks)

oldbest = (240,2752528,8304,263216,992,960,2945,15616,11778,39948,118784,
           126984,475136,737280,1736704,1441793,3014656,3932160,3670024,3145734,2097159,15)
g0 = reduce_graph([e for e,(i,j) in enumerate(E) if oldbest[i]>>j&1])
assert g0[0][0] == 11
pools = [[g0] for _ in range(12)]
best = g0
def rank(g, island):
    key = g[0]
    if island%3==0:
        return key
    if island%3==1:
        return (key[0],key[2],key[1])
    return (key[0],len(g[3]),key[1],key[2])

def insert(g, island):
    pool = pools[island]
    if any(t[1]==g[1] for t in pool):
        return
    pool.insert(0,g)
    pool.sort(key=lambda t: rank(t,island))
    del pool[8:]

def start(seed):
    rng = Random(160000+seed)
    size = rng.choice([1,2,3,4,6,9,18])
    offset = rng.randrange(size)
    side = [rng.randrange(2) if i<4 or seed%4==0 else ((i+offset)//size)%2 for i in V]
    if seed%3==0:
        other = side[:4]+side[4:][::-1]
    else:
        other = side
    mode = seed%5
    def pri(e):
        i,j = E[e]
        typ = 2*side[i]+other[j]
        b = rng.random()
        if mode==0:
            return b+0.9*(i>=4 and j>=4)-1.4*(typ==1)
        if mode==1:
            return b+1.1*(typ in (0,3))-0.6*(typ==1)
        if mode==2:
            return b+0.8*(i>=4 and j>=4)+0.8*(typ in (0,3))
        if mode==3:
            return b+0.8*(i>=4 and j>=4)+0.6*(side[i]==other[j])
        return b+1.3*(i>=4 and j>=4)
    return reduce_graph(sorted(allE,key=pri))

def mutate(parent, donor, rng):
    _, keep, p, f, r, c, orig = parent
    missing = sorted(allE-keep)
    ll = [i for i in V if r[i]==c[p[i]]==5]
    mode = rng.randrange(8)
    protected = set()
    if mode in (0,1,2) and ll:
        x = rng.choice(ll)
        row = rng.randrange(2)
        ix = x if row else p[x]
        incident = [e for e in missing if E[e][0 if row else 1]==ix]
        added = set(rng.sample(incident,min(len(incident),rng.choice([1,2,4,12]))))
        protected = {e for e in keep if E[e][0 if row else 1]==ix}
        if mode==2:
            added.update(rng.sample(missing,5))
    elif mode==3:
        diff = sorted(donor[1]-keep)
        added = set(rng.sample(diff,rng.randrange(len(diff)+1)))
        added.update(rng.sample(missing,2))
    elif mode==4:
        nodes = rng.sample(list(V),rng.choice([1,2,3,4]))
        added = {e for e in missing if any(t in nodes for t in E[e])}
    else:
        added = set(rng.sample(missing, rng.choice([1,2,3,5,8,13,21,34,55])))
    if not added:
        added.add(rng.choice(missing))
    new_bias = rng.choice([0.25,0.65,1.1])
    def priority(e):
        return (rng.random() + new_bias*(e in added) + 1.1*(e in protected))
    return reduce_graph(sorted(sorted(keep|added),key=priority))

hist = Counter()
for seed in range(960):
    g = start(seed)
    hist[g[-1],g[0][0]] += 1
    insert(g,seed%len(pools))
    best = min((best,g),key=lambda t:t[0])
print("structured starts (original,cost):count",sorted(hist.items()),flush=True)
rng = Random(20261203)
sampled = improved = 0
for epoch in range(8):
    eh = Counter()
    for step in range(1800):
        island = step%len(pools)
        pool = pools[island]
        parent = pool[rng.randrange(len(pool))] if rng.random()<0.8 else pool[0]
        if rng.random()<0.08:
            parent = best
        donor = rng.choice(rng.choice(pools))
        g = mutate(parent,donor,rng)
        eh[g[0][0]] += 1
        sampled += 1
        improved += int(g[0][0] < g[-1])
        insert(g,island)
        if g[0] < best[0]:
            best = g
        if best[0][0]==0:
            break
    print("epoch",epoch,"cost histogram",sorted(eh.items()),
          "best (original,cost)",(best[-1],best[0][0]),"pool minima",
          [t[0][0][0] for t in pools],flush=True)
    if not best[0][0]:
        break
print("mutation trials",sampled,"rematching strictly improved",improved)
print("best",show(best),flush=True)
if best[0][0]:
    for g in sorted((q[0] for q in pools),key=lambda t:t[0])[:3]:
        if g[1] != best[1]:
            print("alternative",show(g))
            break
else:
    from itertools import combinations
    d = show(best)
    raw, p = d["outmasks"], d["matching"]
    rows = [sum(1<<j for j in V if j!=i and ((raw[i]|1<<i)>>p[j]&1)) for i in V]
    rev = [sum(1<<i for i in V if rows[i]>>j&1) for j in V]
    full = (1<<n)-1
    cuts = [sum(1<<i for i in s) for a in range(4) for s in combinations(V,a)]
    def reach(A,b,live):
        seen = todo = 1<<b
        while todo:
            u = todo&-todo
            new = A[u.bit_length()-1]&live&~seen
            todo = (todo^u)|new
            seen |= new
        return seen
    for s in cuts:
        live = full^s
        b = (live&-live).bit_length()-1
        assert reach(rows,b,live)==reach(rev,b,live)==live
    cert = []
    for i in V:
        assert rows[i].bit_count()!=4 or rev[i].bit_count()!=4
        for j in V:
            if rows[i]>>j&1:
                rows[i] ^= 1<<j
                s = next(s for s in cuts if not s&((1<<i)|(1<<j)) and
                         not reach(rows,i,full^s)&(1<<j))
                cert.append((i,j,s))
                rows[i] ^= 1<<j
    print("contracted rows",rows,"strong deletion sets",len(cuts),
          "arc witnesses (tail,head,S bitmask)",cert)
```
