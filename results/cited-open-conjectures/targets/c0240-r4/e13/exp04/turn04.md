```python
from collections import Counter, defaultdict
from fractions import Fraction
from time import monotonic

def table(n, s, C, B):
    return tuple((c,b) for b in range(1,B+1)
                 for r in ((b*s) % n,) for c in (-r,n-r) if abs(c)<=C)

def local(n,s,k):
    full = (1<<n)-1
    runs = [list(range(a,a+L)) for a,L in zip((0,s,2*s),(k+2,k+1,k))]
    D = sum(runs,[])
    out = Counter({full:1})
    for run in runs:
        pts = [sum(1<<((x-y)%n) for y in D) for x in run]
        spans = Counter({full:1})
        for i,p in enumerate(pts):
            q = full
            for j in range(i,len(pts)):
                q &= pts[j]
                assert q == p & pts[j]
                spans[q] += 1 << max(0,j-i-1)
        res = defaultdict(int)
        for x,v in out.items():
            for y,w in spans.items():
                res[x&y] += v*w
        out = res
    assert sum(out.values())==1<<(3*k+3) and out.pop(full)==1
    return out

def bits(p):
    while p:
        q = p & -p
        yield q.bit_length()-1
        p ^= q

def rot(p,i,n):
    i %= n
    return ((p<<i) & ((1<<n)-1)) | (p>>(n-i))

def pool(n,p,row):
    prev = 0
    u = 1  # The empty hole, counted once.
    for i in bits(p):
        f = rot(prev,-i,n)
        u += sum(v for q,v in row if not q&f)
        prev |= 1<<i
    return u

def get_levels(w):
    levels = defaultdict(list)
    for p,v in w.items():
        levels[p.bit_count()].append((p,v))
    return levels

begin = monotonic()
for k in range(1,13):
    d = 3*k+3
    V = 1<<d
    C = 3*(k+1)
    reps = {}
    for n in range(6*k+10,12*C+7):
        for s in range(2*k+4,(n-2*k-2)//2+1):
            reps.setdefault(table(n,s,C,6),(n,s))

    # Obtain an attained lower bound for the LARGEST ANCHOR POOL,
    # not a lower bound for the clique number.
    s0 = 2*k+5
    n0 = 3*s0-1
    p0 = 1 | (1<<(s0-1)) | (1<<s0)
    w0 = local(n0,s0,k)
    assert p0 in w0
    attained = pool(n0,p0,[(q,v) for q,v in w0.items() if q.bit_count()>=3])
    best, who = attained,(n0,s0,tuple(bits(p0)))

    # Local nonempty witness labels x-y lie in D-D. The small table
    # determines every equality between them, hence all per-block
    # masses by witness cardinality, without determining pair conflicts.
    shortcache = {}
    checked = 0
    excess = []
    for n,s in reps.values():
        key = table(n,s,2*(k+1),4)
        w = None
        if key not in shortcache:
            w = local(n,s,k)
            levels = get_levels(w)
            mass = Counter({j:sum(v for q,v in row) for j,row in levels.items()})
            shortcache[key] = {m:1+m*sum(v for j,v in mass.items() if j>=m)
                               for m in mass if m>=3}
        coarse = shortcache[key]
        ms = [m for m,u in coarse.items() if u>best]
        if not ms:
            continue
        checked += 1
        if w is None:
            w = local(n,s,k)
        levels = get_levels(w)
        for m in sorted(ms):
            if coarse[m]<=best:
                continue
            row = [item for j,items in levels.items() if j>=m for item in items]
            seen = set()
            for p,_ in levels[m]:
                if p in seen:
                    continue
                seen.update(rot(p,-i,n) for i in bits(p))
                u = pool(n,p,row)
                if u>V:
                    excess.append((n,s,tuple(bits(p)),u))
                if u>best:
                    best,who = u,(n,s,tuple(bits(p)))
    print("k",k,"tables",len(reps),"local_tables",len(shortcache),
          "needed_exact_above_incumbent",checked,"star",V,"max_pool",best,
          "ratio",Fraction(best,V),"attained_at",who,
          "seed_spacing_attains_max",attained==best,
          "first_excess",excess[:1],"seconds",round(monotonic()-begin,1),flush=True)
```

