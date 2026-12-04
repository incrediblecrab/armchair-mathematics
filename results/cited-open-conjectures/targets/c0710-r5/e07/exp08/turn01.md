```python
from math import gcd, isqrt, prod
from itertools import product, combinations
from functools import cache
from collections import Counter, defaultdict
from bisect import bisect_left, bisect_right

ms = list(range(5, 33))
Ns = [((3*m - (1 if m % 2 == 0 else 2))**2 - 1)//24 for m in ms]
def square(x):
    return x >= 0 and isqrt(x)**2 == x

for m, N in zip(ms, Ns):
    assert sum(square(1 + 24*i) for i in range(N)) == m-1
    assert square(1 + 24*N)

def mul(x, y):
    a,b = x
    c,d = y
    return a*c-b*d, a*d+b*c

@cache
def factors(p, e):
    a,b = next((a,isqrt(p-a*a)) for a in range(1,isqrt(p)+1)
               if square(p-a*a))
    out = []
    for k in range(e+1):
        z = (1,0)
        for j in range(e):
            z = mul(z, (a,b if j < k else -b))
        out.append(z)
    return out

# (q,residue) -> (lower endpoint index, upper endpoint index) -> earliest m.
# Retain different endpoint intervals even when they have the same residue.
seeds = defaultdict(dict)

def batch(name, specs):
    c = Counter()
    keys = set()
    largest_fit = smallest_large_span = None
    for spec in specs:
        C = 2*prod(p**e for p,e in spec)
        zs = [(1,1)]
        for p,e in spec:
            zs = [mul(z,f) for z in zs for f in factors(p,e)]
        reps = sorted({tuple(sorted((abs(a),abs(b)))) for a,b in zs})
        assert len(reps) == (prod(e+1 for _,e in spec) +
                             int(all(e%2 == 0 for _,e in spec)))//2
        assert all(u > 0 and u*u+z*z == C for u,z in reps)
        c["norms"] += 1
        c["representations"] += len(reps)
        c["representation_pairs"] += len(reps)*(len(reps)-1)//2
        sides = [(u,z,u*u,z*z) for u,z in reps]
        for (u,z,U,Z),(v,w,V,W) in combinations(sides,2):
            delta = V-U
            G = gcd(delta,W-U)
            d = delta//G
            if d > 15:
                continue
            c["pairs_with_delta/G<=15"] += 1
            # q=delta/g divides G iff g=d*t and t divides G.
            for t in range(1,15//d+1):
                if G%t:
                    continue
                q,g = G//t,d*t
                if gcd(u,q) != 1:
                    continue
                span = (Z-U)//q
                lo = max(2*(g+1), 5+bisect_right(Ns,span))
                witness = (C,u,v,w,z,q,g,span)
                if lo <= 32 and (largest_fit is None or q > largest_fit[0]):
                    largest_fit = (q,witness)
                if q <= 10**6:
                    continue
                c["large_unit_pair_gap_incidences"] += 1
                if smallest_large_span is None or span < smallest_large_span[0]:
                    smallest_large_span = (span,witness)
                if lo > 32:
                    continue
                assert u<v<=w<z and delta == g*q and Z-W == g*q
                assert (W-U)%q == 0 and Z-U == span*q
                c["large_fitting_incidences"] += 1
                key = (q,U%q)
                keys.add(key)
                L = U//q
                ends = (L,L+span)
                seeds[key][ends] = min(lo,seeds[key].get(ends,33))
    print(name, dict(c), "distinct fitting (q,residue):",len(keys))
    print("witness fields: C,u,v,w,z,q,g,span")
    print("largest unit q fitting at some m:",largest_fit,
          "smallest span at large unit q:",smallest_large_span,flush=True)

base = (5,13,17,29,37,41)
batch("exponents 0..2",
      (tuple((p,e) for p,e in zip(base,es) if e)
       for es in product(range(3),repeat=6)))
primes = [p for p in range(5,500,4)
          if all(p%d for d in range(2,isqrt(p)+1))]
batch("four distinct primes",
      (tuple((p,1) for p in ps) for ps in combinations(primes,4)))

def merge(intervals):
    out = []
    for a,b in sorted(intervals):
        if out and a <= out[-1][1]+1:
            out[-1] = (out[-1][0],max(out[-1][1],b))
        else:
            out.append((a,b))
    return out

keycounts, windows, ties, wins = (Counter() for _ in range(4))
best = {}
for (q,res), anchors in seeds.items():
    # The longest windows cover every term needed for this residue.
    hits = []
    for a,b in merge((R-Ns[-1]+1,L+Ns[-1]-1) for L,R in anchors):
        hits.extend(j for j in range(a,b+1) if square(res+q*j))
    for m,N in zip(ms,Ns):
        starts = merge((R-N+1,L) for (L,R),lo in anchors.items() if lo<=m)
        if starts:
            keycounts[m] += 1
        for a,b in starts:
            windows[m] += b-a+1
            # A hit at j contributes to starts j-N+1 through j, inclusive.
            events = Counter({a:0,b+1:0})
            for j in hits[bisect_left(hits,a):bisect_right(hits,b+N-1)]:
                events[max(a,j-N+1)] += 1
                events[min(b,j)+1] -= 1
            positions = sorted(events)
            k = 0
            for s,end in zip(positions,positions[1:]):
                k += events[s]
                if k == m-1:
                    ties[m] += end-s
                if k >= m:
                    wins[m] += end-s
                if m not in best or k > best[m][0]:
                    best[m] = (k,q,res+q*s)

print("union: keys, endpoint intervals:",len(seeds),sum(map(len,seeds.values())))
print("m,N,keys,distinct windows,max hits,benchmark ties,winning windows:")
for m,N in zip(ms,Ns):
    print(m,N,keycounts[m],windows[m],best.get(m,(None,))[0],ties[m],wins[m])
print("total windows, ties, wins:",sum(windows.values()),sum(ties.values()),sum(wins.values()))
if best:
    m = min(best,key=lambda m:(m-best[m][0],m))
    N = Ns[m-5]
    k,q,a = best[m]
    cert = [(i,isqrt(a+i*q)) for i in range(N) if square(a+i*q)]
    assert len(cert) == k
    print("closest window: m,N,a,q,hits,benchmark =",m,N,a,q,cert,
          [(i,isqrt(1+24*i)) for i in range(N) if square(1+24*i)])
```
