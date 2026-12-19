```python
from itertools import combinations, permutations, product
from functools import cache, lru_cache
from time import monotonic

def bits(s):
    while s:
        b = s & -s
        yield b.bit_length() - 1
        s ^= b

def project(m, S):
    return sum(((m >> v) & 1) << i for i, v in enumerate(S))

def append(g, m):
    return tuple(a | (((m >> v) & 1) << len(g)) for v, a in enumerate(g)) + (m,)

def code(g, S):
    return sum(((g[v] >> w) & 1) << j
               for j, (v, w) in enumerate(combinations(S, 2)))

bad = {}
for p in permutations(range(6)):
    if p[0] < p[-1]:
        a = [0]*6
        for v,w in zip(p,p[1:]):
            a[v] |= 1 << w
            a[w] |= 1 << v
        bad.setdefault(code(a, range(5)), set()).add(a[5])

@cache
def classes(n, S):
    a = [0]*32
    for m in range(1 << n):
        a[project(m,S)] |= 1 << m
    return a

@cache
def types(g):
    n = len(g)
    ok = (1 << (1 << n)) - 1
    for S in combinations(range(n),5):
        h = code(g,S)
        if h in bad:
            c = classes(n,S)
            for x in bad[h]:
                ok &= ~c[x]
    return ok

H = tuple((1 << ((v+1)%6)) | (1 << ((v-1)%6)) for v in range(6))
gate = [m for m in bits(types(H)) if m and (types(append(H,m)) >> 64) & 1]
print("Nonzero masks that can have a cycle-zero neighbor:", gate)
print("Gateways missed by train 0,1,2:", [m for m in gate if not m & 7], flush=True)

# The named core contains some witnessed C6 and at most two further vertices.
# After a fresh robber reply overflows this budget, the cops choose which
# unoccupied vertex to forget. Even an old cycle vertex may be forgotten
# when the retained vertices contain another induced C6.
@cache
def hole(g):
    for S in combinations(range(len(g)),6):
        b = sum(1 << v for v in S)
        if any((g[v] & b).bit_count() != 2 for v in S):
            continue
        p = [S[0], next(bits(g[S[0]] & b))]
        while len(p) < 6:
            u = next(bits((g[p[-1]] & b) ^ (1 << p[-2])))
            if u in p:
                break
            p.append(u)
        if len(p) == 6:
            return tuple(p)
    return ()

@cache
def presentation(g):
    p = hole(g)
    if not p:
        return None
    ext = sorted(set(range(len(g))) - set(p))
    best, maps = None, []
    for step in (1,-1):
        for start in range(6):
            q = tuple(p[(start + step*i)%6] for i in range(6))
            for e in permutations(ext):
                order = q + e
                sig = tuple(project(g[v],order[:j]) for j,v in enumerate(order) if j>=6)
                if best is None or sig < best:
                    best, maps = sig, []
                if sig == best:
                    maps.append(tuple(order.index(i) for i in range(len(g))))
    k = H
    for m in best:
        k = append(k,m)
    return k, maps

@lru_cache(120000)
def norm(g,C,r):
    k, maps = presentation(g)
    slots = tuple(bits(C))
    c,u = min((sum(1 << t[v] for v in slots),t[r]) for t in maps)
    return k,c,u

@cache
def erase(g,v):
    lo = (1 << v)-1
    return tuple((a & lo) | ((a >> (v+1)) << v) for i,a in enumerate(g) if i!=v)

def erase_bit(s,v):
    return (s & ((1 << v)-1)) | ((s >> (v+1)) << v)

CAP = 8
@lru_cache(150000)
def name_reply(g,D,t):
    n = len(g)
    if t<n:
        return (norm(g,D,t),)
    k = append(g,t-n)
    if len(k)<=CAP:
        return (norm(k,D,n),)
    ans = set()
    for v in bits(((1 << n)-1) & ~D):
        j = erase(k,v)
        if hole(j):
            ans.add(norm(j,erase_bit(D,v),n-1))
    return tuple(sorted(ans))

@cache
def dom(g,C):
    d = C
    for v in bits(C):
        d |= g[v]
    return d

@cache
def moves(g,C):
    # Distinct cop destinations only: a restriction on cops, not on robber.
    out = set()
    for d in product(*(tuple(bits(g[v] | (1<<v))) for v in bits(C))):
        D = (1<<d[0]) | (1<<d[1]) | (1<<d[2])
        if D.bit_count()==3:
            out.add(D)
    return tuple(sorted(out))

@cache
def incidence(n,v):
    return sum(1 << m for m in range(1<<n) if (m>>v)&1)

@cache
def exterior(g,D):
    a = types(g)
    for v in bits(D):
        a &= ~incidence(len(g),v)
    return a

@cache
def replies(g,D,r):
    n = len(g)
    old = (g[r] | (1<<r)) & ~dom(g,D)
    new = incidence(n,r) & exterior(g,D)
    return tuple(bits(old)) + tuple(n+m for m in bits(new))

@lru_cache(60000)
def options(g,C,r):
    return tuple(sorted(moves(g,C),
                        key=lambda D:(len(replies(g,D,r)),not (dom(g,D)>>r)&1,D)))

deadline = monotonic()+235
visits = 0

@lru_cache(350000)
def win(g,C,r,h):
    global visits
    visits += 1
    if visits % 128 == 0 and monotonic()>deadline:
        raise TimeoutError
    assert not (dom(g,C) >> r)&1
    for D in options(g,C,r):
        if works(g,D,r,h):
            return True
    return False

@lru_cache(300000)
def works(g,D,r,h):
    rr = replies(g,D,r)
    if h == 1 or not rr:
        return not rr
    for t in rr:
        # Empty choice means the abstraction concedes that reply.
        if not any(win(k,c,u,h-1) for k,c,u in name_reply(g,D,t)):
            return False
    return True

first = {"pincer":21, "left":7, "right":28}
branches = [(name,t,name_reply(H,D,t)[0]) for name,D in first.items()
            for t in replies(H,D,5)]
print("First-move branches (vertex IDs <6; otherwise 6+mask):",
      [(name,t) for name,t,_ in branches], flush=True)
found = {}
try:
    for h in range(1,17):
        for name,t,(g,C,r) in branches:
            if (name,t) not in found and win(g,C,r,h):
                found[name,t] = h+1  # cop turns from the post-reply position
        print("post-reply horizon",h+1,"certified branches",sorted(found.items()),
              "cache misses",visits, flush=True)
        for name in first:
            bs = [(nm,t) for nm,t,_ in branches if nm==name]
            if all(b in found for b in bs):
                print("FINITE CAPTURE CERTIFICATE",name,"at most",
                      1+max((found[b] for b in bs),default=1),
                      "cop turns from forced position", flush=True)
        if len(found)==len(branches):
            break
except TimeoutError:
    print("Time cutoff; unfinished horizon is not a negative result.", flush=True)
```
