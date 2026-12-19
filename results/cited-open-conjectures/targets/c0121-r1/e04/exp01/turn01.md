```python
from collections import Counter, defaultdict
from functools import lru_cache
from itertools import product
from math import comb
from fractions import Fraction
from random import Random

# Indices are cyclic. x=(04,48,08), y=(02,46,8:10), z=(03,47,8:11).
# Central powers a=(15,59,19); wing powers b=(13,57,9:11), c=(14,58,09).
# For a central factor the two core tiles form a chain: {}, {i}, {i,i+1}.
# Each chosen tile opens a wing chain with three choices. Its Ptolemy
# factor is V_i=(1+x_i*(1+z_i)/y_i)/z_i. The shorter wing is U_i=(1+z_i)/y_i.

@lru_cache(None)
def C(n, k):
    return comb(n, k) if 0 <= k <= n else 0

def core_fibers(a):
    g = {(0, 0, 0): 1}
    for i, power in enumerate(a):
        for _ in range(power):
            nxt = Counter(g)
            for h, v in g.items():
                s = list(h)
                s[i] += 1
                nxt[tuple(s)] += v
                s[(i+1) % 3] += 1
                nxt[tuple(s)] += v
            g = nxt
    assert sum(g.values()) == 3**sum(a)
    fibers = defaultdict(list)
    for h, v in g.items():
        fibers[h[1]-h[0], h[2]-h[0]].append((h[0], v))
    for f in fibers.values():
        f.sort()
    return fibers

def experiment(a, b, c, samples=0):
    fibers = core_fibers(a)
    stats = Counter()
    best = None
    mixed_best = None
    failure = None
    for f in fibers.values():
        ts, vs = zip(*f)
        if ts[-1]-ts[0]+1 != len(ts) or any(y*y < x*z for x,y,z in zip(vs,vs[1:],vs[2:])):
            stats["bad_core_fibers"] += 1
    def check(d, k, z1, z2):
        nonlocal best, mixed_best, failure
        s = (0,) + d
        weights = []
        for t, g in fibers[d]:
            n = tuple(c[i]+t+s[i] for i in range(3))
            val = g*C(n[0], k[0])*C(n[1], k[1])*C(n[2], k[2])
            val *= C(b[1]+k[1], z1+n[1])*C(b[2]+k[2], z2+n[2])
            if val:
                weights.append((n[0], val))
        if not weights:
            return
        top = b[0]+k[0]
        lo, hi = -weights[-1][0], top-weights[0][0]
        row = [0]*(hi-lo+1)
        contributors = [0]*len(row)
        for n0, val in weights:
            for j in range(top+1):
                idx = j-n0-lo
                row[idx] += val*C(top,j)
                contributors[idx] += 1
        x = tuple(-a[i]+s[(i+1)%3]-s[(i-1)%3]+k[i] for i in range(3))
        y = tuple(-b[i]-k[i] for i in range(3))
        fixed = (*x,y[0],y[1],z1,y[2],z2)  # displayed seed order with 03 removed
        stats["rows"] += 1
        stats["rows_with_fiber_collision"] += max(contributors)>1
        stats["interior_centers"] += len(row)-2 if len(row)>2 else 0
        gap = 0 in row
        bad_lc = any(v*v < u*w for u,v,w in zip(row,row[1:],row[2:]))
        m = row.index(max(row))
        bad_uni = any(u>v for u,v in zip(row[:m],row[1:m+1])) or any(u<v for u,v in zip(row[m:],row[m+1:]))
        if gap or bad_lc or bad_uni:
            stats["bad_rows"] += 1
            if failure is None:
                failure = (fixed,lo,row,gap,bad_lc,bad_uni)
        for j in range(1,len(row)-1):
            num, den = row[j]**2, row[j-1]*row[j+1]
            if not den:
                continue
            if best is None or num*best[1] < best[0]*den:
                best = (num,den,fixed,lo,tuple(row),lo+j)
            if min(contributors[j-1:j+2]) >= 2 and (mixed_best is None or num*mixed_best[1] < mixed_best[0]*den):
                mixed_best = (num,den,fixed,lo,tuple(row),lo+j)
    if not samples:
        for d,f in fibers.items():
            s = (0,) + d
            low,high = f[0][0],f[-1][0]
            for k in product(*(range(c[i]+high+s[i]+1) for i in range(3))):
                tmin = max(low, *(k[i]-c[i]-s[i] for i in range(3)))
                for z1 in range(-c[1]-high-s[1],b[1]+k[1]-c[1]-tmin-s[1]+1):
                    for z2 in range(-c[2]-high-s[2],b[2]+k[2]-c[2]-tmin-s[2]+1):
                        check(d,k,z1,z2)
    else:
        rng = Random(837243)
        keys = [d for d,f in fibers.items() if len(f)>=3]
        seen = set()
        for _ in range(samples):
            d = rng.choice(keys)
            t,_ = rng.choice(fibers[d][1:-1])
            n = tuple(c[i]+t+s for i,s in enumerate((0,)+d))
            k = tuple(rng.randrange(v+1) for v in n)
            # Sample z1,z2 at least two steps from both ends of this
            # height contribution whenever its support is wide enough.
            def r(i):
                w = b[i]+k[i]
                e = min(2,w//2)
                return rng.randint(e,w-e)-n[i]
            key = (d,k,r(1),r(2))
            if key not in seen:
                check(*key)
                seen.add(key)
    def brief(record):
        return None if record is None else str(Fraction(record[0],record[1]))
    print("powers",a,b,c,"mode",("sampled" if samples else "exhaustive"),
          "core_fibers",len(fibers),dict(stats),
          "min_ratio",brief(best),"min_three_mixed",brief(mixed_best),flush=True)
    if failure:
        print("FAIL fixed8,q_start,row,gap,bad_LC,bad_U:", failure,flush=True)
    if mixed_best:
        _,_,fixed,lo,row,q = mixed_best
        print("mixed witness: fixed8 =",fixed,"q_start =",lo,"row =",row,"center =",q,flush=True)

for a,b,c,N in [
    ((3,2,1),(0,0,0),(0,0,0),0),
    ((2,1,3),(0,0,0),(0,0,0),0),
    ((1,3,2),(0,0,0),(0,0,0),0),
    ((3,2,1),(1,0,2),(0,2,1),0),
    ((3,2,1),(2,1,1),(1,1,1),0),
    ((9,5,3),(0,0,0),(0,0,0),4000),
    ((9,5,3),(2,4,1),(3,1,2),4000),
    ((17,7,4),(3,2,5),(2,4,1),4000),
]:
    experiment(a,b,c,N)
```
