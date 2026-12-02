```python
from itertools import product, combinations, permutations
from collections import Counter, defaultdict
from functools import cache
from time import monotonic
import signal

start = monotonic()

def transpose(p):
    return tuple(sum(x >= j for x in p) for j in range(1, p[0] + 1))

def inputs(r):
    return [tuple(sum(g[i:]) for i in range(r))
            for g in product((1, 2), repeat=r-1)]

@cache
def columns(r, h, right):
    return tuple(a for a in combinations(range(r), h)
                 if all(x <= y for x, y in zip(a, right)))

def expand(a, b):
    # Far-Eastern reading of a straight tableau of shape b.
    # Start at a; every prefix must remain a partition.
    r = len(a)
    states = {(a, ()): 1}
    for h in reversed(transpose(b)):
        nxt = defaultdict(int)
        for (p, right), mult in states.items():
            for col in columns(r, h, right):
                q = list(p)
                for i in col:
                    q[i] += 1
                    if i and q[i] > q[i-1]:
                        break
                else:
                    nxt[tuple(q), col] += mult
        states = nxt
    out = Counter()
    for (p, _), mult in states.items():
        out[p] += mult
    return out

def connected(a, c):
    rows = [i for i in range(len(a)) if c[i] > a[i]]
    return bool(rows) and all(c[i+1] > a[i] for i in range(rows[0], rows[-1]))

def pad(p, n):
    return p + (0,) * (n-len(p))

def norm(p):
    return tuple(x-p[-1] for x in p)

def dual(p):
    return tuple(p[0]-x for x in reversed(p))

def canonical(a, b, c):
    t = tuple(sorted((norm(a), norm(b), dual(c))))
    return min(t, tuple(sorted(map(dual, t))))

def outer(a, b, d):
    h, rem = divmod(sum(a)+sum(b)+sum(d), len(a))
    assert rem == 0
    return tuple(h-x for x in reversed(d))

def omit(p, i):
    return p[:i]+p[i+1:]

@cache
def reduce_key(t):
    # Equality on a rank-one or corank-one Horn inequality:
    # one LR factor is GL(1), the other deletes the three indices.
    a, b, d = t
    n = len(a)
    if n <= 3:
        return t
    c = outer(a, b, d)
    for i, x in enumerate(a):
        for j, y in enumerate(b):
            for k in (i+j, i+j+1-n):
                if 0 <= k < n and x+y == c[k]:
                    return reduce_key(canonical(omit(a,i), omit(b,j), omit(c,k)))
    return t

def orient(t):
    options = []
    for side in (t, tuple(map(dual,t))):
        for a,b,d in permutations(side):
            c = outer(a,b,d)
            options.append(((sum(x>0 for x in b), sum(b), c[0]), (a,b,c)))
    return min(options)[1]

def lr(a, b, c, m=1):
    # Direct skew LR rule. Remove all copies of the largest remaining
    # letter as a horizontal strip; impose the reverse-row-word ballot
    # inequalities between it and the previously removed strip.
    n = len(c)
    a = tuple(m*x for x in pad(a,n))
    b = tuple(m*x for x in b if x)
    c = tuple(m*x for x in c)
    if sum(c) != sum(a)+sum(b) or any(x>y for x,y in zip(a,c)):
        return 0
    bounds = {}
    for k in range(1,len(b)+1):
        p = pad(b[:k-1],n)
        lo = tuple(max(a[j]+p[n+i-1-j] for j in range(i,n)) for i in range(n))
        hi = tuple(min(a[j]+p[i-j] for j in range(i+1)) for i in range(n))
        bounds[k] = lo, hi

    @cache
    def rec(k, rho, later):
        if not k:
            return int(rho == a)
        lo, hi = bounds[k]
        required = []
        lower, upper = [], []
        for i in range(n):
            lower.append(max(0, rho[i]-hi[i]))
            cap = rho[i]-max(lo[i],rho[i+1] if i+1<n else 0)
            upper.append(min(cap,0) if i<k-1 else cap)
            required.append(sum(later[:i+2]))
        if any(x>y for x,y in zip(lower,upper)):
            return 0
        lsum, usum = [0]*(n+1), [0]*(n+1)
        for i in reversed(range(n)):
            lsum[i] = lsum[i+1]+lower[i]
            usum[i] = usum[i+1]+upper[i]
        total = b[k-1]
        if not lsum[0] <= total <= usum[0]:
            return 0
        strip = [0]*n
        def put(i, used):
            if i == n:
                s = tuple(strip)
                return rec(k-1,tuple(x-y for x,y in zip(rho,s)),s)
            l = max(lower[i], required[i]-used, total-used-usum[i+1])
            u = min(upper[i], total-used-lsum[i+1])
            ans = 0
            for z in range(l,u+1):
                strip[i] = z
                ans += put(i+1,used+z)
            return ans
        return put(0,0)
    try:
        return rec(len(b),c,(0,)*n)
    finally:
        rec.cache_clear()

groups = defaultdict(list)
base = Counter()
for r in (4,5):
    parts = inputs(r)
    for i,a in enumerate(parts):
        for b in parts[i:]:
            prod = expand(a,b)
            for x,y in ((a,b),) if a==b else ((a,b),(b,a)):
                for c,v in prod.items():
                    if v!=3 or c[0]<8 or not connected(x,c):
                        continue
                    at,bt,ct = map(transpose,(x,y,c))
                    n = len(ct)
                    key = reduce_key(canonical(pad(at,n),pad(bt,n),ct))
                    groups[key].append((r,x,y,c))
                    base[r] += 1
print("qualifying ordered triples by input rank:",dict(base))
print("inequivalent reduced keys by residual rank:",
      dict(sorted(Counter(len(t[0]) for t in groups).items())),flush=True)

class BatchTimeout(Exception): pass
def timeout(*_): raise BatchTimeout()
signal.signal(signal.SIGALRM,timeout)
signal.alarm(max(1, int(282-(monotonic()-start))))
hist = defaultdict(Counter)
examples = {}
finished = 0
try:
    for t, members in sorted(groups.items(),key=lambda z:(len(z[0][0]),z[0])):
        abc = orient(t)
        counts = tuple(lr(*abc,m) for m in (1,2,3,4))
        assert counts[0]==3, (members[0],abc,counts)
        for r,x,y,c in members:
            hist[r][counts] += 1
            examples.setdefault((r,counts),(x,y,c))
        finished += 1
        if counts not in ((3,5,7,9),(3,6,10,15)):
            r,x,y,c = members[0]
            direct = tuple(map(transpose,(x,y,c)))
            print("possible hit; original, transposed, reduced counts:",
                  (x,y,c),direct,counts,flush=True)
            print("unreduced direct skew-tableau counts:",
                  tuple(lr(*direct,m) for m in (1,2,3,4)),flush=True)
            break
except BatchTimeout:
    print("batch timed out; next reduced key:", t, "representative:", members[0])
finally:
    signal.alarm(0)
print("completed keys:",finished,"of",len(groups))
for r in (4,5):
    print("rank",r,"ordered-triple histogram:",dict(hist[r]))
for (r,v),abc in sorted(examples.items()):
    print("example rank",r,"original",abc,"transposed",tuple(map(transpose,abc)),"counts",v)
print("seconds:",round(monotonic()-start,2))
```
