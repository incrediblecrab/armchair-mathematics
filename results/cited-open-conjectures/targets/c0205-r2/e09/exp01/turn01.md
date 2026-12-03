```python
import itertools as it
import math
import random
import time
from collections import Counter
import numpy as np

def bits(mask):
    while mask:
        b = mask & -mask
        yield b.bit_length() - 1
        mask ^= b

def matching(rows, forced=()):
    n = len(rows)
    owner = [-1] * n
    ans = [-1] * n
    used = 0
    for i, j in forced:
        if ans[i] >= 0 or owner[j] >= 0:
            return None
        ans[i], owner[j] = j, i
        used |= 1 << j
    def push(i):
        nonlocal seen
        choices = rows[i] & ~seen
        while choices:
            b = choices & -choices
            choices ^= b
            if seen & b:
                continue
            seen |= b
            j = b.bit_length() - 1
            if owner[j] < 0 or push(owner[j]):
                owner[j], ans[i] = i, j
                return True
        return False
    for i in sorted(range(n), key=lambda i: (rows[i] & ~used).bit_count()):
        if ans[i] < 0:
            seen = used
            push(i)
    return ans

def seed_core(n, trial, initial_slack):
    rng = random.Random(971003 * n + trial)
    full = (1 << n) - 1
    rows, cols = [full] * n, [full] * n
    sub = [np.zeros(1, dtype=np.int32) for _ in range(n)]
    slack = initial_slack.copy()
    order = list(it.product(range(n), repeat=2))
    rng.shuffle(order)
    mode = trial % 8
    a = n // 2
    def preferred(edge):
        i, j = edge
        if mode == 0: return True
        if mode == 1: return j <= i + 3
        if mode == 2: return (j-i) % n < 7
        if mode == 3: return abs(j-i) <= 3
        if mode == 4: return (i//4 == j//4 or (j-i) % n <= 3)
        if mode == 5: return -6 <= j-i <= 3
        if (i < a) == (j < a): return True
        if i < a: return i < 3 and j == a+i
        if mode == 6: return j in ((i-a) % a, (i-a+1) % a)
        return i-a < 3 and j == i-a
    order.sort(key=preferred)
    hr = set(rng.sample(range(n), n//2))
    hc = set(rng.sample(range(n), n//2))
    if mode >= 6:
        hr, hc = set(range(a, n)), set(range(a))
    protect = (trial // 8) % 2
    deferred = []
    def attempt(i, j):
        if rows[i].bit_count() <= 4 or cols[j].bit_count() <= 4:
            return
        affected = sub[j] | (1 << i)
        if slack[affected].min() == 0:
            return
        slack[affected] -= 1
        rows[i] ^= 1 << j
        cols[j] ^= 1 << i
        sub[j] = np.concatenate((sub[j], affected))
    for i, j in order:
        if (protect and preferred((i,j)) and
            ((i in hr and rows[i].bit_count() == 5) or
             (j in hc and cols[j].bit_count() == 5))):
            deferred.append((i,j))
        else:
            attempt(i,j)
    for i,j in deferred:
        attempt(i,j)
    return tuple(rows), cols, sub, slack

def certificate(rows, diagonal):
    n = len(rows)
    inv = {j:i for i,j in enumerate(diagonal)}
    assert len(inv) == n and all(rows[i] >> diagonal[i] & 1 for i in range(n))
    out = [sum(1 << inv[j] for j in bits(r) if inv[j] != i)
           for i,r in enumerate(rows)]
    arcs = [(i,j) for i,r in enumerate(out) for j in bits(r)]
    rev = [sum(1 << i for i in range(n) if out[i] >> j & 1) for j in range(n)]
    deg = [(rev[i].bit_count(),out[i].bit_count()) for i in range(n)]
    assert all(min(p) >= 3 and p != (3,3) for p in deg)
    full = (1 << n)-1
    dels = [sum(1 << i for i in S)
            for s in range(3) for S in it.combinations(range(n),s)]
    def reach(adj, u, S):
        q = seen = 1 << u
        while q:
            b = q & -q
            add = adj[b.bit_length()-1] & ~(seen | S)
            seen |= add
            q = (q ^ b) | add
        return seen
    for S in dels:
        u = next(bits(full ^ S))
        assert reach(out,u,S) == reach(rev,u,S) == full ^ S
    seps = []
    for u,v in arcs:
        out[u] ^= 1 << v
        S = next(S for S in dels if not (S & ((1<<u)|(1<<v)))
                 and not (reach(out,u,S) >> v & 1))
        seps.append((u,v,tuple(bits(S))))
        out[u] ^= 1 << v
    print("HIT n, diagonal, degree(in,out), strong deletion counts:",
          n, diagonal, deg, [math.comb(n,s) for s in range(3)])
    print("arcs and their separators:", seps, flush=True)
    raise SystemExit

def search(n, trial, core, cols, sub, slack, st):
    full = (1 << n)-1
    edges = [(i,j) for i,r in enumerate(core) for j in bits(r)]
    adds = [(i,j) for i,r in enumerate(core) for j in bits(full ^ r)]
    m = len(adds)
    pairs = (math.comb(m,2)
             - sum(math.comb(n-r.bit_count(),2) for r in core)
             - sum(math.comb(n-c.bit_count(),2) for c in cols))
    st['tested'].update({0:1, 1:m, 2:pairs})
    lowcols = sum(1<<j for j,c in enumerate(cols) if c.bit_count()==4)
    allowed = [r & ~lowcols if r.bit_count()==4 else r for r in core]
    diag = matching(allowed)
    d = diag.count(-1)
    st['deficiency'][d] += 1
    if not st['best'] or d < st['best'][0]:
        st['best'][:] = [d,trial,core]
    if d == 0:
        certificate(core,diag)
    if d > 2:
        return
    st['rankpass'].update({t:v for t,v in ((1,m),(2,pairs)) if d<=t})

    # For every core edge e collect exactly the violated sets in core-e.
    # An addition repairs such a set U iff it enters a column absent in (core-e)[U].
    union = np.zeros(1 << n,dtype=np.int32)
    for i,r in enumerate(core):
        b = 1 << i
        union[b:2*b] = union[:b] | r
    live = [[] for _ in adds]
    for i,j in edges:
        z = sub[j] | (1<<i)
        tight = z[slack[z] == 0]
        assert len(tight), ("nonminimal core", n, trial, i, j)
        W = [(int(u), (full ^ int(union[u])) | (1<<j)) for u in tight]
        for h,(a,b) in enumerate(adds):
            live[h].append(sum(1<<v for v,(u,missing) in enumerate(W)
                               if not ((u>>a & 1) and (missing>>b & 1))))

    def compatible(hs):
        extra = [adds[h] for h in hs]
        ur = sum(1<<i for i,j in extra)
        uc = sum(1<<j for i,j in extra)
        fixed = extra[:]
        L = live[hs[0]]
        K = L if len(hs)==1 else live[hs[1]]
        for z,(i,j) in enumerate(edges):
            if L[z] & K[z]:
                continue
            if (ur>>i & 1) or (uc>>j & 1) or not (allowed[i]>>j & 1):
                return None
            ur |= 1<<i
            uc |= 1<<j
            fixed.append((i,j))
        return fixed

    def finish(hs, fixed):
        M = matching(allowed,fixed)
        if -1 not in M:
            rows = list(core)
            for h in hs:
                i,j = adds[h]
                rows[i] |= 1<<j
            certificate(rows,M)

    viable = []
    for h in range(m):
        fixed = compatible((h,))
        if fixed is not None:
            viable.append(h)
            if d <= 1:
                st['Rpass'][1] += 1
                finish((h,),fixed)
    for h,g in it.combinations(viable,2):
        i,j = adds[h]
        a,b = adds[g]
        if i==a or j==b:
            continue
        fixed = compatible((h,g))
        if fixed is not None:
            st['Rpass'][2] += 1
            finish((h,g),fixed)

ns = range(13,17)
base = {n: np.fromiter((n-min(n,u.bit_count()+3) for u in range(1<<n)),
                        dtype=np.int8) for n in ns}
stats = {n:{**{s:Counter() for s in ('tested','rankpass','Rpass','deficiency')},
            'best':[]} for n in ns}
seen = {n:set() for n in ns}
start = time.monotonic()
for trial in range(512):
    for n in ns:
        core,cols,sub,slack = seed_core(n,trial,base[n])
        if core not in seen[n]:
            seen[n].add(core)
            search(n,trial,core,cols,sub,slack,stats[n])
    if time.monotonic()-start > 185:
        break
print("completed trials per n:", trial+1)
for n in ns:
    s = stats[n]
    print("n",n,"tested by additions",dict(s['tested']),
          "core matching deficiency",dict(sorted(s['deficiency'].items())),
          "passed rank bound",dict(s['rankpass']),
          "also passed forced-removable compatibility",dict(s['Rpass']),
          "best [deficiency, trial, row masks]",s['best'])
```
