```python
from collections import Counter
from itertools import combinations
from random import Random
import numpy as np
from scipy.optimize import linear_sum_assignment

# Grow the seed bank one order at a time. Every extension adds a protected
# matching edge and at least three old neighbors at each of its ends.
# Rematching is still unrestricted except for the exactly determined forced edges.
prior = {
    9: ((163,225,348,43,348,39,94,418,401), (7,5,3,1,4,2,6,8,0)),
    10: ((525,355,652,780,279,226,588,403,568,240), (0,1,7,3,4,5,2,8,9,6)),
    11: ((27,539,612,1413,600,360,356,706,1425,1188,1570), (0,3,5,8,4,6,2,9,7,10,1)),
    12: ((1065,2834,1548,396,432,928,526,105,424,2119,3154,3153),
         (0,11,3,2,7,8,9,6,5,1,4,10)),
}

def bits(mask):
    while mask:
        b = mask & -mask
        yield b.bit_length()-1
        mask ^= b

def transpose(rows):
    cols = [0]*len(rows)
    for i,r in enumerate(rows):
        for j in bits(r):
            cols[j] |= 1<<i
    return tuple(cols)

def normalize(rows, match):
    inv = [0]*len(rows)
    for i,j in enumerate(match):
        inv[j] = i
    return tuple(sum(1<<inv[j] for j in bits(r)) for r in rows)

def context(n):
    f = (1<<n)-1
    sub = [1]*(f+1)
    layers = [0]*(n-3)
    for u in range(1,f+1):
        a = u & -u
        sub[u] = sub[u^a] | (sub[u^a]<<a)
        d = n-3-u.bit_count()
        if d >= 0:
            layers[d] |= 1<<u
    return f,sub,layers

def thin_opt(raw, ctx, rng):
    n = len(raw)
    f,sub,base = ctx
    rows,cols = list(raw),list(transpose(raw))
    lr = [r.bit_count() for r in rows]
    lc = [c.bit_count() for c in cols]
    layers = base.copy()
    def decrement(loss):
        for d in range(1,len(layers)):
            a = loss & layers[d]
            layers[d-1] |= a
            layers[d] ^= a
    for c in cols:
        loss = sub[f^c]
        assert not loss & layers[0]
        decrement(loss)
    work = [(i,j,rng.random()) for i,r in enumerate(rows) if lr[i]>4
            for j in bits(r ^ (1<<i)) if lc[j]>4]
    # Some deletion orders explicitly avoid spending the last unit of degree
    # surplus on a shore. No order changes the exact Hall acceptance test.
    degree_bias = rng.choice((0.,.45,1.3,3.))
    pair_bias = rng.choice((0.,.4,1.1))
    while work:
        def priority(e):
            i,j,t = e
            return t + degree_bias*((lr[i]==5)+(lc[j]==5)) + pair_bias*(
                (lr[i]==5 and lc[i]==4)+(lc[j]==5 and lr[j]==4))
        h = min(range(len(work)),key=lambda a:priority(work[a]))
        i,j,_ = work[h]
        work[h] = work[-1]
        work.pop()
        if lr[i]<=4 or lc[j]<=4:
            continue
        z = f ^ cols[j]
        loss = sub[z | (1<<i)] ^ sub[z]
        if loss & layers[0]:
            continue
        rows[i] ^= 1<<j
        cols[j] ^= 1<<i
        lr[i] -= 1
        lc[j] -= 1
        decrement(loss)
    cost = np.full((n,n),10000,dtype=np.int32)
    forced = []
    for i,r in enumerate(rows):
        for j in bits(r):
            cost[i,j] = 128*int(lr[i]==lc[j]==4) + rng.randrange(8)
            if lr[i]>4 and lc[j]>4:
                z = f^cols[j]
                if not layers[0] & (sub[z | (1<<i)] ^ sub[z]):
                    assert i==j
                    forced.append(i)
    for i in forced:
        c = cost[i,i]
        cost[i,:] = cost[:,i] = 10000
        cost[i,i] = c
    ind,match = linear_sum_assignment(cost)
    c = cost[ind,match]
    assert max(c)<200
    opt = int(sum(c//128))
    idcost = sum(lr[i]==lc[i]==4 for i in range(n))
    bound = max(0,lr.count(4)+lc.count(4)-n+len(forced))
    assert bound<=opt<=idcost
    R = normalize(rows,match)
    return R,transpose(R),opt,idcost,bound,len(forced)

class Bank:
    def __init__(self,n):
        self.bins = [[] for _ in range(n+1)]
        self.keys = [set() for _ in range(n+1)]
    def add(self,r,c,opt,rng):
        def profile(x,y):
            high = sum(1<<j for j,t in enumerate(y) if t.bit_count()>4)
            return tuple(sorted((t.bit_count(),(t&high).bit_count()) for t in x))
        key = (profile(r,c),profile(c,r))
        bucket,keys = self.bins[opt],self.keys[opt]
        if key in keys:
            return
        if len(bucket)==75:
            i = rng.randrange(len(bucket))
            keys.remove(bucket[i][0])
            bucket[i] = (key,r,c)
        else:
            bucket.append((key,r,c))
        keys.add(key)
    def draw(self,rng):
        levels = [i for i,b in enumerate(self.bins) if b]
        u = rng.random()
        levels = levels[:1] if u<.48 else levels[:3] if u<.85 else levels
        _,r,c = rng.choice(self.bins[rng.choice(levels)])
        return r,c

def extend(parent,rng,mode):
    r,c = parent
    m = len(r)
    old = list(range(m))
    def choose(side,other,anchor):
        if mode in (0,1,2):
            # A partial twin preserves many of its parent's tight Hall sets.
            avail = list(bits(side[anchor]))
            q = min(len(avail),rng.choice((3,3,4,4,len(avail))))
            return rng.sample(avail,q)
        if mode==3:
            return sorted(old,key=lambda j:rng.random()-
                          .7*(other[j].bit_count()==4))[:rng.choice((3,4))]
        return rng.sample(old,rng.randint(3,min(6,m)))
    a = rng.randrange(m)
    b = rng.choice(tuple(bits(r[a]))) if mode==0 else a if mode==1 else rng.randrange(m)
    heads = choose(r,c,a)
    tails = choose(c,r,b)
    out = list(r)+[(1<<m)|sum(1<<j for j in heads)]
    for i in tails:
        out[i] |= 1<<m
    return out

def perturb(parent,rng):
    r,c = parent
    n = len(r)
    out = list(r)
    for _ in range(rng.randint(1,4)):
        i,j = rng.randrange(n),rng.randrange(n)
        if rng.randrange(2):
            for a in bits(c[j]):
                if rng.randrange(3):
                    out[a] |= r[i] & rng.getrandbits(n)
        else:
            out[i] |= rng.getrandbits(n)
    return out

def audit(rows,claimed):
    n = len(rows)
    f = (1<<n)-1
    adj = [a^(1<<i) for i,a in enumerate(rows)]
    rev = transpose(adj)
    degrees = [(a.bit_count(),b.bit_count()) for a,b in zip(adj,rev)]
    assert degrees.count((3,3))==claimed
    cuts = [sum(1<<v for v in s) for h in range(3) for s in combinations(range(n),h)]
    def reach(u,s,v=None):
        seen = work = 1<<u
        while work:
            b = work & -work
            i = b.bit_length()-1
            r = adj[i] if i!=u or v is None else adj[i] & ~(1<<v)
            add = r & ~(s|seen)
            work = (work^b)|add
            seen |= add
        return seen
    for s in cuts:
        assert all(reach(u,s)==f^s for u in bits(f^s))
    witnesses = []
    for u,a in enumerate(adj):
        for v in bits(a):
            for s in cuts:
                if s & ((1<<u)|(1<<v)):
                    continue
                z = reach(u,s,v)
                if z & (1<<v)==0:
                    witnesses.append((u,v,s,z))
                    break
            else:
                raise AssertionError(("noncritical",u,v))
    print("B row masks, identity optimal:",rows,"D out-masks:",adj,
          "degrees (out,in):",degrees,"strong cuts:",len(cuts),
          "critical arcs:",len(witnesses),flush=True)
    if claimed==0:
        print("per arc (u,v,separator mask,reachable mask):",witnesses,flush=True)

def main():
    bank = Bank(4)
    bank.add((15,)*4,(15,)*4,4,Random(4))
    for n in range(5,13):
        rng = Random(397001+n)
        prev,bank = bank,Bank(n)
        ctx = context(n)
        best = None
        if n in prior:
            r = normalize(*prior[n])
            r,c,z,_,_,_ = thin_opt(r,ctx,rng)
            bank.add(r,c,z,rng)
            best = (z,r)
        hist,imp,gap = Counter(),Counter(),Counter()
        for trial in range(3200 if n<9 else 9000):
            if trial%4==3:
                raw = perturb(bank.draw(rng),rng)
            else:
                raw = extend(prev.draw(rng),rng,rng.randrange(5))
            r,c,z,orig,bound,nforced = thin_opt(raw,ctx,rng)
            hist[z] += 1
            imp[orig-z] += 1
            gap[z-bound] += 1
            bank.add(r,c,z,rng)
            if best is None or z<best[0]:
                best = (z,r)
            if z==0:
                print("ZERO at n,trial",n,trial,flush=True)
                audit(r,0)
                return
        print("n",n,"optimum histogram",sorted(hist.items()),
              "protected minus optimum",sorted(imp.items()),
              "optimum minus degree/forced bound",sorted(gap.items()),flush=True)
        if n>=9:
            audit(best[1],best[0])

main()
```
