```python
from itertools import permutations, combinations
from collections import Counter, deque
from functools import lru_cache
import random

seed = [394,457,56,387,97,22,52,84,100]
def bits(x):
    while x:
        b = x & -x
        yield b.bit_length()-1
        x -= b

def transpose(r):
    t = [0]*len(r)
    for u,a in enumerate(r):
        for v in bits(a):
            t[v] |= 1<<u
    return tuple(t)

def reach(r,u,allowed):
    seen = 0
    todo = (1<<u) & allowed
    while todo:
        seen |= todo
        w = 0
        for x in bits(todo):
            w |= r[x]
        todo = w & allowed & ~seen
    return seen

@lru_cache(None)
def tests(n):
    S = [s for k in range(3) for s in combinations(range(n),k)]
    alltests = (1<<len(S))-1
    alive = [alltests]*n
    roots = [0]*n
    for j,s in enumerate(S):
        for v in s:
            alive[v] ^= 1<<j
        roots[next(v for v in range(n) if v not in s)] |= 1<<j
    return S, alltests, alive, roots

# One bit per deletion set; a bit propagates only through surviving vertices.
def propagate(r,initial,alive):
    seen = list(initial)
    q = deque(i for i,x in enumerate(seen) if x)
    queued = set(q)
    while q:
        u = q.popleft()
        queued.remove(u)
        for v in bits(r[u]):
            d = seen[u] & alive[v] & ~seen[v]
            if d:
                seen[v] |= d
                if v not in queued:
                    q.append(v)
                    queued.add(v)
    return seen

def bypass_fail(r,u,v):
    _,_,alive,_ = tests(len(r))
    rr = list(r)
    rr[u] ^= 1<<v
    start = [0]*len(r)
    start[u] = alive[u]
    return (alive[u] & alive[v]) & ~propagate(rr,start,alive)[v]

def audit(r):
    n = len(r)
    t = transpose(r)
    S,alltests,alive,roots = tests(n)
    fail = 0
    for a in (r,t):
        got = propagate(a,roots,alive)
        for v in range(n):
            fail |= alive[v] & ~got[v]
    passed = len(S)-fail.bit_count()
    if fail:
        return passed,None
    heavy = [(u,v) for u,a in enumerate(r) for v in bits(a)
             if a.bit_count()>3 and t[v].bit_count()>3]
    crit = {}
    for u,v in heavy:
        bad = bypass_fail(r,u,v)
        if bad:
            crit[u,v] = S[(bad & -bad).bit_length()-1]
    return passed,(heavy,crit)

# Local labels 0,1 = gates; 2 = entry (seed 8); 3 = exit (seed 7).
# Gate-to-gate arcs are selected globally, never once per contributing sector.
variants = []
stats = Counter()
for rev in range(2):
    A = transpose(seed) if rev else seed
    for p,q in permutations(range(7),2):
        names = [p,q,8,7]+[v for v in range(7) if v not in (p,q)]
        idx = {v:i for i,v in enumerate(names)}
        r0 = [sum(1<<idx[v] for v in bits(A[u])) for u in names]
        gateopts = (r0[0]>>1 & 1) | ((r0[1]&1)<<1)
        r0[0] &= ~3
        r0[1] &= ~3
        def private_ok(r):
            t = transpose(r)
            for i in range(2,9):
                a = r[i].bit_count() + (i==3)
                b = t[i].bit_count() + (i==2)
                if min(a,b)<3 or max(a,b)<4:
                    return False
            return True
        assert private_ok(r0)
        opt = []
        for u,a in enumerate(r0):
            for v in bits(a):
                s = list(r0)
                s[u] ^= 1<<v
                if private_ok(s):
                    opt.append((u,v))
        for mask in range(1<<len(opt)):
            r = list(r0)
            for j in bits(mask):
                u,v = opt[j]
                r[u] ^= 1<<v
            if not private_ok(r):
                continue
            stats["degree-compatible local thinnings"] += 1
            keep = 508
            if reach(r,2,keep)!=keep or reach(transpose(r),3,keep)!=keep:
                stats["failed gate-pair deletion locally"] += 1
                continue
            # These bypasses use no outside arc and no gate-to-gate arc.
            t = transpose(r)
            removable = [(u,v) for u,a in enumerate(r) for v in bits(a)
                         if a.bit_count()>=4 and t[v].bit_count()>=4
                         and not bypass_fail(r,u,v)]
            desc = (rev,p,q,tuple((names[opt[j][0]],names[opt[j][1]]) for j in bits(mask)))
            variants.append((tuple(r),gateopts,desc,tuple(removable)))
print("local census", dict(stats), "pass",len(variants))
print("unconditionally removable local arcs per passing variant",
      sorted(Counter(len(z[3]) for z in variants).items()))

def build(triple,g):
    r = [0]*23
    if g&1: r[0] |= 2
    if g&2: r[1] |= 1
    for i,(a,_,_,_) in enumerate(triple):
        f = [0,1]+list(range(2+7*i,9+7*i))
        for u,row in enumerate(a):
            for v in bits(row):
                r[f[u]] |= 1<<f[v]
        r[f[3]] |= 1<<(2+7*((i+1)%3))
    return tuple(r)

if variants:
    rng = random.Random(231426)
    rank = sorted(variants,key=lambda z:(len(z[3]),sum(a.bit_count() for a in z[0])))
    trials = [(z,z,z) for z in variants]
    trials += [tuple(rng.choice(rank[:max(1,len(rank)//4)]) for _ in range(3))
               for j in range(180)]
    trials += [tuple(rng.choice(rank) for _ in range(3)) for j in range(220)]
    seen = set()
    counts = Counter()
    histogram = Counter()
    best = None
    for triple in trials:
        avail = triple[0][1] | triple[1][1] | triple[2][1]
        for g in range(4):
            if g & ~avail:
                continue
            r = build(triple,g)
            if r in seen:
                continue
            seen.add(r)
            t = transpose(r)
            if any(min(a.bit_count(),b.bit_count())<3 or max(a.bit_count(),b.bit_count())<4
                   for a,b in zip(r,t)):
                counts["degree fail"] += 1
                continue
            passed, result = audit(r)
            if result is None:
                counts["connectivity fail"] += 1
                continue
            heavy,crit = result
            bridges = [(3+7*i,2+7*((i+1)%3)) for i in range(3)]
            assert passed==277 and all(e in crit for e in bridges)
            for u,v in bridges:
                s = list(r)
                s[u] ^= 1<<v
                assert not (reach(s,u,(1<<23)-4) >> v & 1)
            rem = len(heavy)-len(crit)
            counts["strong and no (3,3)"] += 1
            histogram[rem] += 1
            key = (rem,-len(crit),r)
            if best is None or key<best[0]:
                best = (key,tuple(z[2] for z in triple),g,heavy,crit)
    print("full adjacency screen",dict(counts),"removable histogram",sorted(histogram.items()))
    if best:
        (rem,_,r),desc,g,h,c = best
        print("best: rows",list(r),"local descriptions",desc,"gate mask",g)
        print("arcs",sum(x.bit_count() for x in r),"passed",277,"heavy",len(h),
              "critical:first separator",sorted(c.items()),"removable",sorted(set(h)-c.keys()))
```
