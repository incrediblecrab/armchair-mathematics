```python
from collections import Counter
from itertools import combinations
from random import Random
import numpy as np
from scipy.optimize import linear_sum_assignment

START = {
    9: [163,99,205,298,93,180,348,418,306],
    10: [525,99,652,780,278,227,588,467,312,688],
    11: [279,1066,612,1421,600,120,836,736,403,1665,1122],
    12: [1065,2322,1548,396,432,680,78,449,928,2567,3154,3153],
}

def bits(mask):
    while mask:
        b = mask & -mask
        yield b.bit_length()-1
        mask ^= b

def setup(n):
    f = (1 << n)-1
    sub = [1]*(f+1)
    layers = [0]*(n-3)
    for u in range(1,f+1):
        b = u & -u
        sub[u] = sub[u^b] | (sub[u^b] << b)
        d = n-3-u.bit_count()
        if d >= 0:
            layers[d] |= 1 << u
    return f, sub, layers

def transpose(rows,n):
    cols = [0]*n
    for i,r in enumerate(rows):
        for j in bits(r):
            cols[j] |= 1 << i
    return cols

def initialize(rows,ctx):
    n = len(rows)
    f, sub, start = ctx
    cols = transpose(rows,n)
    layers = start.copy()
    for c in cols:
        miss = sub[f^c]
        assert not miss & layers[0]
        for d in range(1,len(layers)):
            a = miss & layers[d]
            layers[d-1] |= a
            layers[d] ^= a
    return cols, layers

def thin(rows, protected, old, rng, ctx):
    n = len(rows)
    f, sub, _ = ctx
    cols,layers = initialize(rows,ctx)
    order = [(i,j) for i,r in enumerate(rows) if r.bit_count()>4
             for j in bits(r ^ (1 << protected[i])) if cols[j].bit_count()>4]
    preference = rng.uniform(.25,1.3)
    order.sort(key=lambda e: rng.random() - preference*((old[e[0]] >> e[1]) & 1))
    for i,j in order:
        if rows[i].bit_count()==4 or cols[j].bit_count()==4:
            continue
        z = f ^ cols[j]
        loss = sub[z | (1 << i)] ^ sub[z]
        if loss & layers[0]:
            continue
        rows[i] ^= 1 << j
        cols[j] ^= 1 << i
        for d in range(1,len(layers)):
            a = loss & layers[d]
            layers[d-1] |= a
            layers[d] ^= a
    return tuple(rows),cols,layers[0]

def optimize(rows,cols,tight,protected,rng,ctx):
    n = len(rows)
    f,sub,_ = ctx
    cost = np.full((n,n),10000,dtype=np.int32)
    forced = []
    heavy = 0
    original = 0
    for i,r in enumerate(rows):
        low = r.bit_count()==4
        for j in bits(r):
            lowj = cols[j].bit_count()==4
            ll = int(low and lowj)
            cost[i,j] = ll*100 + rng.randrange(8)
            if j==protected[i]:
                original += ll
            if not (low or lowj):
                z = f ^ cols[j]
                if not (tight & (sub[z | (1<<i)] ^ sub[z])):
                    assert j==protected[i]
                    forced.append((i,j))
                else:
                    heavy += 1
    for i,j in forced:
        c = cost[i,j]
        cost[i,:] = cost[:,j] = 10000
        cost[i,j] = c
    ind,match = linear_sum_assignment(cost)
    c = cost[ind,match]
    assert max(c)<200
    opt = int(sum(c//100))
    bound = max(0, sum(r.bit_count()==4 for r in rows) +
                sum(c.bit_count()==4 for c in cols) - n + len(forced))
    assert bound <= opt <= original
    return (opt, bound, -heavy), tuple(map(int,match)), original, tuple(forced)

def mutate(parent,match,rng):
    n = len(parent)
    rows = list(parent)
    f = (1<<n)-1
    typ = rng.randrange(5)
    if typ==0:
        i,j = rng.randrange(n),rng.randrange(n)
        rows[i] |= rng.getrandbits(n)
        for a in range(n):
            if rng.randrange(2):
                rows[a] |= 1<<j
    elif typ==1:
        cols = transpose(parent,n)
        bad = [i for i in range(n) if parent[i].bit_count()==cols[match[i]].bit_count()==4]
        if bad:
            for i in rng.sample(bad,min(len(bad),rng.randint(1,3))):
                rows[i] |= 1 << rng.choice(tuple(bits(f^rows[i])))
                rows[rng.choice(tuple(bits(f^cols[match[i]])))] |= 1 << match[i]
    elif typ==2:
        left = rng.sample(range(n),rng.randint(2,5))
        right = rng.sample(range(n),rng.randint(2,5))
        m = sum(1<<j for j in right)
        for i in left:
            rows[i] |= m
    additions = rng.randint(1, n*(2 if typ==3 else 1))
    for _ in range(additions):
        rows[rng.randrange(n)] |= 1<<rng.randrange(n)
    return rows

def audit(rows,match,claimed):
    n = len(rows)
    f = (1<<n)-1
    adj = [sum(1<<v for v,j in enumerate(match) if v!=u and r>>j&1)
           for u,r in enumerate(rows)]
    rev = transpose(adj,n)
    pairs = [(r.bit_count(),c.bit_count()) for r,c in zip(adj,rev)]
    assert pairs.count((3,3))==claimed
    def reach(u,s,skip=-1):
        seen = work = 1<<u
        while work:
            b = work & -work
            i = b.bit_length()-1
            r = adj[i] if i!=u or skip<0 else adj[i] & ~(1<<skip)
            new = r & ~(s|seen)
            seen |= new
            work = (work^b) | new
        return seen
    cuts = [sum(1<<i for i in t) for m in range(3) for t in combinations(range(n),m)]
    for s in cuts:
        assert all(reach(u,s)==f^s for u in bits(f^s))
    witnesses = []
    for u,r in enumerate(adj):
        for v in bits(r):
            for s in cuts:
                if not (s & ((1<<u)|(1<<v))):
                    a = reach(u,s,v)
                    if not (a >> v & 1):
                        witnesses.append((u,v,s,a))
                        break
            else:
                raise AssertionError(("noncritical",u,v))
    print("direct audit: out masks",adj,"(out,in)",pairs,"strong cuts",len(cuts),
          "critical arcs",len(witnesses),flush=True)
    if claimed==0:
        print("all (tail,head,separator mask,reachable mask):",witnesses,flush=True)

def experiment():
    for n in range(9,13):
        ctx = setup(n)
        f = ctx[0]
        rng = Random(260391+n)
        ident = tuple(range(n))
        best = None
        bestkey = None
        different = set()
        hist, gaps, improve = Counter(), Counter(), Counter()
        for restart in range(80):
            if restart%5==1:
                raw = [f]*n
            elif restart%5==2:
                p = list(range(n))
                rng.shuffle(p)
                raw = [0]*n
                for a,i in enumerate(p):
                    raw[i] = sum(1 << p[(a+t)%n] for t in range(4))
            elif restart%5==0 or best is None:
                raw = START[n].copy()
            else:
                raw = None
            if raw is not None:
                rows,cols,tight = thin(raw,ident,[0]*n,rng,ctx)
                score,match,orig,forced = optimize(rows,cols,tight,ident,rng,ctx)
                cur = (score,rows,match)
            else:
                cur = best[:3]
            elite = cur
            for step in range(180):
                if step and step%30==0:
                    cur = elite
                _,parent,protected = cur
                rows,cols,tight = thin(mutate(parent,protected,rng),protected,parent,rng,ctx)
                score,match,orig,forced = optimize(rows,cols,tight,protected,rng,ctx)
                opt,bound,negheavy = score
                hist[opt] += 1
                improve[orig-opt] += 1
                gaps[opt-bound] += 1
                different.add(rows)
                candidate = (score,rows,match)
                key = (opt,-(orig-opt),bound,negheavy)
                if bestkey is None or key<bestkey:
                    bestkey,best = key,(*candidate,protected,orig,forced)
                if opt==0:
                    print("ZERO",n,"rows",rows,"match",match,"forced",forced,flush=True)
                    audit(rows,match,0)
                    return
                if score<elite[0] or (score==elite[0] and rng.random()<.30):
                    elite = candidate
                if (score<=cur[0] or
                    (opt==cur[0][0] and rng.random()<.55) or
                    (opt==cur[0][0]+1 and rng.random()<.10) or rng.random()<.012):
                    cur = candidate
        print("n",n,"samples",sum(hist.values()),"distinct labeled seeds",len(different),
              "optimum histogram",sorted(hist.items()),"improvement histogram",sorted(improve.items()),
              "optimum minus degree/forced bound",sorted(gaps.items()),flush=True)
        print("best (score=(opt,bound,-critical high-high),rows,optimal matching,"
              "protected matching,original cost,forced)",best,flush=True)
        audit(best[1],best[2],best[0][0])

experiment()
```
