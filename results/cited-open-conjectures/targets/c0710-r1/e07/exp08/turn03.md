```python
from bisect import bisect_right
from collections import Counter, defaultdict
from itertools import combinations
from math import gcd, isqrt

def sq(n):
    return n >= 0 and isqrt(n)**2 == n

sources = [tuple(map(int, s.split("/"))) for s in """
1/3 1/8 1/12 1/15 1/16 1/24 1/40 1/48 1/56 1/60 1/120 1/168 1/264 1/280
9/8 9/40 9/56 25/8 25/24 25/48 25/168 49/24 49/40 49/120
121/24 121/120 121/168 121/240 121/840 169/120 169/168 169/240 169/840
289/120 361/120 361/840 529/840 1849/840 3721/840 5041/9240
""".split()]
labels = ("benchmark", "+ 40 short blocks", "+ containing 57-windows",
          "+ all 57-windows on the same source progressions")

# Deduplicate source triples up to a common square factor. Keep the
# smallest scope supplying each triple and an explicit source witness.
triples = {}
for u, v in sources:
    fifth = [n for n in range(19) if sq(u+v*n)][4]
    # Three distinct roots x<y<z in a 57-window give
    # 4z-4 <= z^2-x^2 <= 56v. This covers all integer translates.
    roots = [x for x in range(14*v+2) if (x*x-u) % v == 0]
    ns = [(x*x-u)//v for x in roots]
    for i, x in enumerate(roots):
        stop = bisect_right(ns, ns[i]+56)
        for j, k in combinations(range(i+1, stop), 2):
            ix = (ns[i], ns[j], ns[k])
            if (u,v) == (1,24) and 0 <= ix[0] and ix[2] <= 56:
                level = 0
            elif 0 <= ix[0] and ix[2] <= 18:
                level = 1
            elif max(fifth, ix[2])-min(0, ix[0]) <= 56:
                level = 2
            else:
                level = 3
            g = gcd(x, gcd(roots[j], roots[k]))
            key = tuple((roots[a]//g)**2 for a in (i,j,k))
            if key not in triples or triples[key][0] > level:
                triples[key] = (level, (u,v), ix, g)

shapes = defaultdict(list)
for ts, (level, src, ns, g) in triples.items():
    for t, ix in ((ts,ns), (ts[::-1],ns[::-1])):
        t1,t2,t3 = t
        d = gcd(t2-t1,t3-t1)
        shape = (abs(t2-t1)//d, abs(t3-t1)//d)
        shapes[shape].append((t1,t3-t1,level,(src,ix,g)))

products = defaultdict(list)
for r,s in combinations(range(-56,57),2):
    if r*s and max(0,s)-min(0,r) <= 56:
        products[r*s].append((r+s,r,s))

def record(store,key,level,witness):
    if key not in store or store[key][0] > level:
        store[key] = level,witness

counts = [Counter() for _ in labels]
slopes, endpoints, full, lifts = {}, {}, {}, {}
for K,pairs in products.items():
    for triple in combinations(sorted(pairs),3):
        (z1,r1,s1),(z2,r2,s2),(z3,r3,s3) = triple
        ends = (r1,s1,r2,s2,r3,s3)
        lo,hi = max(0,-min(ends)),min(56,56-max(ends))
        if lo > hi:
            continue
        d = gcd(z2-z1,z3-z1)
        shape = ((z2-z1)//d,(z3-z1)//d)
        for t1,dt,level,src in shapes.get(shape,()):
            ct = counts[level]
            ct["matches"] += 1
            d = gcd(z3-z1,dt)
            kn,kd = (z3-z1)//d,dt//d
            if kd < 0:
                kn,kd = -kn,-kd
            wn = kn*t1-kd*z1
            disc = wn*wn-4*K*kd*kd
            if not sq(disc):
                continue
            ct["rational discriminants"] += 1
            for num in {wn-isqrt(disc),wn+isqrt(disc)}:
                if not sq(2*num*kn):
                    continue
                ct["square-scale roots"] += 1
                d = gcd(num,2*kd)
                p,B = num//d,2*kd//d
                vals = tuple(p+B*e for e in ends)
                for c in range(lo,hi+1):
                    A = p-B*c
                    witness = (c,K,tuple(zip(ends[::2],ends[1::2])),(p,B),src)
                    record(lifts,(c,K,p,B),level,witness)
                    record(slopes,(A,B),level,witness)
                    for C in vals:
                        if C <= 0:
                            continue
                        key = (A,B,C)
                        record(endpoints,key,level,witness)
                        if all(sq(C*y) for y in vals):
                            record(full,key,level,witness)

# A positive anchor anywhere in the target exhausts all positive square
# scalings of that slope that can have a hit, up to identical hit masks.
anywhere = {}
for (A,B),(level,witness) in slopes.items():
    for j in range(57):
        C = A+B*j
        if C > 0:
            record(anywhere,(A,B,C),level,witness)

bench = tuple(j for j in range(57) if sq(1+24*j))
print("benchmark:",bench)
cache = {}
for key in anywhere:
    A,B,C = key
    cache[key] = tuple(j for j in range(57) if sq(C*(A+B*j)))

def results(store,level):
    hist, best, wins = Counter(), None, None
    for (A,B,C),(lev,witness) in store.items():
        if lev > level:
            continue
        hits = cache[A,B,C]
        hist[len(hits)] += 1
        rank = (len(hits),-B*C,-abs(A*C))
        if best is None or rank > best[0]:
            best = (rank,(57,B*C,A*C),hits,
                    tuple(isqrt(C*(A+B*j)) for j in hits),witness)
        if wins is None:
            for m in range(5,len(hits)+1):
                t = m//2
                bm = t*(3*t+(1 if m%2 else -1))//2
                for i in range(len(hits)+1-m):
                    n = max(6,hits[i+m-1]-hits[i]+1)
                    if n <= bm:
                        start = min(hits[i],57-n)
                        a,q = C*(A+B*start),B*C
                        actual = tuple(j for j in range(n) if sq(a+q*j))
                        reference = tuple(j for j in range(n) if sq(1+24*j))
                        assert len(actual) > len(reference)
                        wins = ((n,q,a),actual,reference)
                        break
                if wins is not None:
                    break
    return sorted(hist.items()),best,wins

for level,label in enumerate(labels):
    print("\nSCOPE",label)
    print("primitive source triples:",sum(v[0]<=level for v in triples.values()))
    print("sieve:",dict(sum(counts[:level+1],Counter())))
    print("distinct centered lifts / target slopes:",
          *(sum(v[0]<=level for v in store.values()) for store in (lifts,slopes)))
    for name,store in (("matched endpoint",endpoints),
                       ("all six proposed endpoints square",full),
                       ("arbitrary positive anchor",anywhere)):
        hist,best,win = results(store,level)
        print(name,"hist:",hist,"shorter-or-equal-window win:",win)
        if best:
            print("  best (N,q,a), indices, roots, lift witness:",best[1:])
```
