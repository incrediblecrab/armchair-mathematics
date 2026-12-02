```python
from itertools import combinations
from collections import Counter
from math import gcd

p = 31
full = (1 << p) - 1
inv = [0] + [pow(a, -1, p) for a in range(1, p)]
pts = [(x,y) for y in range(1,p) for x in range(p)]
def bits(xs):
    return sum(1 << x for x in xs)
def ids(z):
    while z:
        b = z & -z
        yield b.bit_length()-1
        z ^= b
def rot(z,s):
    return ((z << s) | (z >> (p-s))) & full
# Zero encodes a horizontal secant; otherwise the bit indexes -dx/dy.
slope = [[0 if y == v else 1 << ((u-x)*inv[(y-v)%p] % p)
          for u,v in pts] for x,y in pts]

def axes(k):
    seen = set()
    for tail in combinations(range(2,p),k-2):
        A = (0,1)+tail
        if bits(A) in seen:
            continue
        for a in A:
            for b in A:
                if a != b:
                    m = inv[(b-a)%p]
                    seen.add(bits((m*(v-a)%p for v in A)))
        yield A

def capacities(A, D):
    k = len(A)
    ref = bits(A)
    other = tuple(ids(full ^ ref))
    images = []
    for y in range(1,p):
        base = bits((a*inv[y]%p for a in A))
        images.extend(rot(base, -x*inv[y]%p) for x in range(p))
    assert images[0] == ref
    groups = {}
    for q in range(1,len(pts)):
        req = (images[q] | slope[0][q]) & ~ref
        if req.bit_count() <= D-k:
            groups[req] = groups.get(req,0) | (1 << q)
    out = []
    best = 1
    for extra in range(D-k+1):
        pool = {}
        for req,group in groups.items():
            n = extra-req.bit_count()
            if req == 0 or n < 0:
                continue
            if n == 0:
                pool[req] = pool.get(req,0) | group
            else:
                for tail in combinations(ids(full & ~(ref|req)), n):
                    em = req | bits(tail)
                    pool[em] = pool.get(em,0) | group
        common = groups.get(0,0)
        def search(chosen, cand, allowed):
            nonlocal best
            while len(chosen)+len(cand) > best:
                q = cand.pop()
                if len(chosen)+1 >= k:
                    counts = {}
                    for u in chosen:
                        s = slope[q][u]
                        n = counts[s] = counts.get(s,0)+1
                        if n >= k or (n == k-1 and s & images[q]):
                            break
                    else:
                        n = -1
                    if n != -1:
                        continue
                best = max(best,len(chosen)+1)
                if len(chosen)+1+len(cand) > best:
                    row = slope[q]
                    nxt = [u for u in cand if not (row[u] & ~allowed)]
                    search(chosen+[q], nxt, allowed)
        # When only zero-extra vertices suffice, their mutual slopes can
        # still require extra bits, including bits in no nonzero group.
        if common.bit_count()+1 > best:
            for tail in combinations(other,extra):
                em = bits(tail)
                pool.setdefault(em,0)
        for em, z in pool.items():
            z |= common
            if z.bit_count()+1 > best:
                search([0],list(ids(z)),ref|em)
        out.append(best)
    return tuple(out)

def budgets(r,left,low):
    if not r:
        yield ()
    else:
        for x in range(low,left//r+1):
            for tail in budgets(r-1,left-x,x):
                yield (x,)+tail
def maxpop(ds, caps, k):
    if min(caps)<1:
        return 0
    best = 0
    for i, (d,c) in enumerate(zip(ds,caps)):
        for t in range(d+1,d+c+1):
            lim = min(t,30+k-t)
            rest = [min(u,lim-b) for j,(b,u) in enumerate(zip(ds,caps)) if j!=i]
            if min(rest)>=1:
                best=max(best,t-d+sum(rest))
    return best

for k in range(3,8):
    work = []
    for r in range(2,30//k+1):
        for ds in budgets(r,30,k):
            E = 30-sum(ds)
            caps = tuple(min(30-d-max(ds[:i]+ds[i+1:]), E+(r-2)*min(k,d-k+1))
                         for i,d in enumerate(ds))
            if maxpop(ds,caps,k)>=31-k:
                work.append((ds,caps))
    profiles = Counter()
    examples = {}
    D = 8
    for A in axes(k):
        prof = capacities(A,D)
        mu = sum(A)*inv[k]%p
        expected = 1
        if mu in A:
            centered = {(a-mu)%p for a in A}
            expected = sum({a*v%p for a in centered} == centered for v in range(1,p))
        assert prof[0]==expected,(A,prof,expected)
        profiles[prof] += 1
        examples.setdefault(prof,A)
    assert max(a[0] for a in profiles) == gcd(k-1,30)
    def survives(ds,caps,prof):
        us = [min(c,prof[d-k]) if d<=D else c for d,c in zip(ds,caps)]
        return sum(us)>=31-k and maxpop(ds,us,k)>=31-k
    separate = tuple(map(max,zip(*profiles)))
    survivors = []
    profile_uses = Counter()
    for ds,caps in work:
        hits = [prof for prof in profiles if survives(ds,caps,prof)]
        if hits:
            survivors.append(ds)
            profile_uses.update(hits)
    print("k, axis orbits, C_k(k..8), pair-cut budgets, separate survivors, common survivors:",
          k,sum(profiles.values()),separate,len(work),
          sum(survives(ds,caps,separate) for ds,caps in work),len(survivors),flush=True)
    print("surviving budgets by (r,max d):",sorted(Counter((len(ds),max(ds)) for ds in survivors).items()),
          flush=True)
    print("usable profiles (number of axes, example axis, number of budgets):",
          [(a,profiles[a],examples[a],n) for a,n in sorted(profile_uses.items())],flush=True)
    if len(survivors)<=36:
        print("budgets:",survivors,flush=True)
```
