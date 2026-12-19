```python
from collections import Counter, defaultdict
from itertools import combinations, combinations_with_replacement
from math import gcd
from time import monotonic

def mask(xs):
    return sum(1 << x for x in set(xs))

def indices(x):
    while x:
        b = x & -x
        yield b.bit_length() - 1
        x ^= b

def representatives(h, N):
    P = ([(i,0,0) for i in range(5)] + [(0,1,0)] if h == 6 else
         [(0,0,0),(1,0,0),(2,0,0),(0,1,0),(1,1,0),(0,0,1),(1,0,1)])
    T = {tuple(map(sum, zip(*triple))) for triple in combinations_with_replacement(P,3)}
    def diff(x,y):
        return max(tuple(a-b for a,b in zip(x,y)), tuple(b-a for a,b in zip(x,y)))
    E = sorted({diff(x,y) for x,y in combinations(T,2)})
    bits = {e:1<<j for j,e in enumerate(E)}
    forbidden = 0
    for x,y in combinations(P,2):
        forbidden |= bits[diff(x,y)]
    rays = defaultdict(list)
    by_slope = defaultdict(list)
    for (p,q,r),u in bits.items():
        by_slope[q,r].append((p,u))
        if q or r:
            k = gcd(p,q,r)
            rays[p//k,q//k,r//k].append((k,u))
    low = {0}
    for ray in rays.values():
        for j in range(1,max(k for k,u in ray)+1):
            t = sum(u for k,u in ray if k%j == 0)
            if not t & forbidden:
                low.add(t)
    seen, tasks = set(), []
    for n in range(h+1,N+1):
        lookup = []
        for (q,r),items in by_slope.items():
            tab = [0]*n
            for p,u in items:
                tab[-p%n] |= u
            lookup.append((q,r,tab))
        def typ(a,b):
            t = 0
            for q,r,tab in lookup:
                t |= tab[(q*a+r*b)%n]
            return t
        for a in range(5 if h == 6 else 3, n if h == 6 else n-1):
            for b in ([0] if h == 6 else range(a+2,n-1)):
                t = typ(a,b)
                if t in seen:
                    continue
                if h == 6:
                    orb = {t,typ(4-a,0)}
                else:
                    orb = {t,typ(b,a),typ(1-a,1-b),typ(1-b,1-a)}
                assert not orb & seen
                seen |= orb
                tasks.append((n,a,b,len(orb)))
    assert low <= seen
    print("CATALOGUE", h, "scanned_to", N, "rank_le_one", len(low),
          "realizable_types", len(seen), "orbits", len(tasks),
          "max_first_n", max(n for n,_,_,_ in tasks), flush=True)
    return tasks

def certify(n,D,limit,seeds=()):
    # Direct modular computation, without quotienting any formal labels.
    h = len(D)
    sig = [mask((i-d)%n for d in D) for i in range(n)]
    xs = {}
    for d in D:
        parts = [(0,(1<<n)-1)]
        for p in D:
            j = (p-d)%n
            parts += [(x | (1<<j), v & sig[j]) for x,v in parts]
        xs.update(parts)
    seed_sigs = [xs[s] for s in seeds]
    groups = Counter(v for v in xs.values() if all(v&w for w in seed_sigs))
    assert 0 not in groups
    best_star = max(sum(w for s,w in groups.items() if s>>t&1) for t in range(n))
    assert best_star <= limit
    if not seeds:
        assert best_star == limit
    S = sorted((s for s in groups if s.bit_count()>1),
               key=lambda s:(-groups[s],-s.bit_count(),s))
    W = [groups[s] for s in S]
    supports = [0]*n
    for i,s in enumerate(S):
        for j in indices(s):
            supports[j] |= 1<<i
    adj = []
    for i,s in enumerate(S):
        v = 0
        for j in indices(s):
            v |= supports[j]
        adj.append(v ^ (1<<i))

    nodes, root, root_colors = 0, 0, 0
    def search(A,need):
        nonlocal nodes,root,root_colors
        nodes += 1
        if need <= 0:
            return ()
        left, bound, nc, order = A, 0, 0, []
        while left:
            nc += 1
            avail, largest, used = left, 0, 0
            while avail:
                u = avail & -avail
                i = u.bit_length()-1
                assert not used & S[i]
                used |= S[i]
                largest = max(largest,W[i])
                order.append((u,i,bound+largest))
                left ^= u
                avail = (avail ^ u) & ~adj[i]
            bound += largest
        if nodes == 1:
            root, root_colors = bound, nc
        for u,i,ub in reversed(order):
            if ub < need:
                break
            sol = search(A & adj[i], need-W[i])
            if sol is not None:
                return (i,)+sol
            A ^= u
        return None

    sol = search((1<<len(S))-1,limit+1)
    if sol is not None:
        chosen = {S[i] for i in sol}
        family = sorted(x for x,v in xs.items() if v in chosen)
        blocks = [mask((d+t)%n for d in D) for t in range(n)]
        assert all(any((x|y)&~b == 0 for b in blocks)
                   for x,y in combinations_with_replacement(family,2))
        print("EXCEEDS",n,D,"bound",limit,"omissions",family,flush=True)
        raise SystemExit
    return sum(groups.values()), len(groups), best_star, root_colors, root, nodes

def holes(h,a,b):
    return (0,1,2,3,4,a) if h==6 else (0,1,2,a,a+1,b,b+1)

start = monotonic()
for h,N in ((6,60),(7,117)):
    stats, weighted = Counter(), Counter()
    for n,a,b,mult in representatives(h,N):
        D = holes(h,a,b)
        if n==9 and h==7 and (a,b) in ((3,6),(4,7)):
            B = set(range(n))-set(D)
            target = [mask((i+t)%n for i in B) for t in range(n)]
            code = (0,63,455,504)
            cosets = {tuple(sorted(x^c for c in code)) for x in range(1<<n)}
            assert len(cosets)==128
            assert all(not any(t & ~(x&y) == 0 for t in target)
                       for C in cosets for x,y in combinations(C,2))
            mode = "four_word_cosets"
        else:
            *_,nodes = certify(n,D,1<<h)
            mode = "root_coloring" if nodes==1 else "branching"
        stats[mode] += 1
        weighted[mode] += mult
    print("DIRECT_EXACT",h,"by_orbit",dict(stats),"by_type",dict(weighted),
          "elapsed",round(monotonic()-start,2),flush=True)

n,a,b = 17,4,10
D = holes(7,a,b)
seeds = [mask([(-i)%n,(1-i)%n]) for i in (0,a,b)]
for d,lim,ss in [(holes(6,8,0),64,()),(D,128,()),(D,30,seeds)]:
    result = certify(n,d,lim,ss)
    print("SAMPLE n,D,seeds",n,d,ss,
          "(vertices,signatures,best_star,root_colors,root_weight_bound,search_nodes)",
          result,flush=True)

maxima = [131,193,384,24704,49282]
family = [x for x in range(1<<n) if any(x & ~y == 0 for y in maxima)]
blocks = [mask((d+t)%n for d in D) for t in range(n)]
assert set(seeds)<=set(family) and len(family)==30
pair_count = sum(any((x|y)&~d == 0 for d in blocks)
                 for x,y in combinations_with_replacement(family,2))
assert pair_count==465
print("SEEDED_LOWER",maxima,len(family),pair_count,flush=True)
```
