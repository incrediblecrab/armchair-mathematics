```python
from itertools import combinations, permutations, product
from functools import cache, lru_cache
from collections import Counter
from time import monotonic

def bits(s):
    while s:
        b = s & -s
        yield b.bit_length()-1
        s ^= b

def project(m,S):
    return sum(((m>>v)&1)<<i for i,v in enumerate(S))

def append(g,m):
    return tuple(a | (((m>>v)&1)<<len(g)) for v,a in enumerate(g))+(m,)

H = tuple((1<<((i-1)%6)) | (1<<((i+1)%6)) for i in range(6))
ROOT = (1,2,3)
OPEN = ((0,2,4),(0,1,2),(2,3,4))

def code(g,S):
    return sum(((g[v]>>w)&1)<<i for i,(v,w) in enumerate(combinations(S,2)))

bad1,bad2 = {},{}
for p in permutations(range(6)):
    if p[0]>p[-1]:
        continue
    a = [0]*6
    for v,w in zip(p,p[1:]):
        a[v] |= 1<<w
        a[w] |= 1<<v
    bad1.setdefault(code(a,range(5)),set()).add(a[5])
    if a[4]&32:
        bad2.setdefault((code(a,range(4)),a[4]&15),set()).add(a[5]&15)

@cache
def planes(n):
    U = (1<<(1<<n))-1
    return tuple((U//((1<<(1<<v))+1))<<(1<<v) for v in range(n))

@cache
def classes(n,S):
    row = [(1<<(1<<n))-1]
    for v in S:
        b = planes(n)[v]
        row = [a & ~b for a in row]+[a & b for a in row]
    return row

@lru_cache(12000)
def types(g):
    n = len(g)
    u = (1<<(1<<n))-1
    for S in combinations(range(n),5):
        d = bad1.get(code(g,S))
        if d:
            cl = classes(n,S)
            for x in d:
                u &= ~cl[x]
    return u

def moves(g,C):
    return sorted({tuple(sorted(t)) for t in product(*(tuple(bits(g[v]|(1<<v))) for v in C))})

# A static graph must supply first replies to ALL cop moves simultaneously.
# Enumerate minimal support sets of masks in N(5) that already suffice to
# answer every hole-only cop move through turn two. A hole vertex is an
# exact individual, not a mask; no names are assumed for its possible twins.
mandatory = []
for D in moves(H,ROOT):
    occupied = sum(1<<v for v in set(D))
    threat = occupied | H[D[0]] | H[D[1]] | H[D[2]]
    if (H[5]|32) & ~threat:
        continue
    opts = frozenset(m for m in bits(types(H)) if m&32 and not m&occupied)
    mandatory.append(opts)
req = sorted({q for q in mandatory if not any(w<q for w in mandatory)},
             key=lambda x:(len(x),tuple(sorted(x))))
supports = {frozenset()}
for q in req:
    a = {s | {m} for s in supports for m in q} | {s for s in supports if s&q}
    supports = {s for s in a if not any(t<s for t in a)}
reflect = tuple((4-i)%6 for i in range(6))
def refl(s):
    return tuple(sorted(project(m,reflect) for m in s))
supports = sorted(tuple(sorted(s)) for s in supports)
reps = [s for s in supports if s<=refl(s)]
print("Exact simultaneous first-reply requirements:",[tuple(sorted(q)) for q in req])
print("Minimal mask supports, labeled / reflection orbits by size:",
      sorted(Counter(map(len,supports)).items()),sorted(Counter(map(len,reps)).items()),flush=True)

# For each minimal support, choose an actual representative of EACH type.
# Enumerate all P6-free choices of mutual edges among those representatives.
# No restriction is placed on any other vertex or on cycle-zero neighbors.
def completions(s):
    def visit(g,i):
        if i==len(s):
            yield g
            return
        ok = types(g)
        for x in range(1<<i):
            m = s[i] | (x<<6)
            if (ok>>m)&1:
                yield from visit(append(g,m),i+1)
    yield from visit(H,0)

# Upper bound in all supergraphs of a particular core. Cops may move to
# any witnessed vertex. A type is a neighborhood on the ENTIRE core.
# For the last reply, all types are allowed unless joining the two
# exterior vertices would induce P6 with four named vertices.
def certificate(g):
    n = len(g)
    ok = types(g)
    N = tuple(a|(1<<i) for i,a in enumerate(g))
    ext = planes(n)
    @cache
    def safe(D):
        a,b,c = D
        return (((1<<n)-1) & ~(N[a]|N[b]|N[c]), ok & ~(ext[a]|ext[b]|ext[c]))
    @cache
    def possible_neighbors(m):
        u = ok
        for S in combinations(range(n),4):
            proj = project(m,S)
            bans = bad2.get((code(g,S),proj))
            if bans:
                cl = classes(n,S)
                for b in bans:
                    u &= ~cl[b]
        return u | (1<<m)  # pass, even if an edge between distinct copies is forbidden
    @cache
    def second(D):
        return [(F,*safe(F)) for F in moves(g,D)]
    @cache
    def can_close(D,t):
        if t<n:
            old,new = N[t],ext[t]
        else:
            m = t-n
            old,new = m,possible_neighbors(m)
        return any(not (a & old or b & new) for F,a,b in second(D))
    wins = {}
    ds = moves(g,ROOT)
    # First try all two-turn tactics; they do not need pair compatibility.
    for D in ds:
        a,b = safe(D)
        rr = tuple(bits(a & N[5])) + tuple(n+m for m in bits(b & ext[5]))
        wins[D] = rr
    quick = [D for D,rr in wins.items() if not rr]
    if quick:
        return 2,quick[0]
    for D in sorted(ds,key=lambda d:len(wins[d])):
        if all(can_close(D,t) for t in wins[D]):
            return 3,D
    return None,None

counts = Counter()
by_support = []
t0 = monotonic()
stop = False
for s in sorted(reps,key=lambda t:(len(t),t)):
    cnt = Counter()
    sample = {}
    for g in completions(s):
        if monotonic()-t0>220 or len(g)>12:
            stop = True
            break
        rank,D = certificate(g)
        cnt[rank] += 1
        counts[rank] += 1
        if rank not in sample:
            sample[rank] = (tuple(g[i]&((1<<i)-1) for i in range(6,len(g))),D)
    by_support.append((s,dict(cnt),sample))
    if len(by_support)<=12:
        print("Support",s,"completion ranks",dict(cnt),"examples",sample,flush=True)
    if stop:
        break
print("Processed support orbits",len(by_support),"of",len(reps),"cutoff",stop,
      "core totals: capture by turn 2, turn 3, not certified",
      [counts[j] for j in (2,3,None)],flush=True)
print("Whole support orbits certified (no assumptions on other vertices):",
      [(s,cnt) for s,cnt,_ in (by_support[:-1] if stop else by_support)
       if cnt and None not in cnt][:60],flush=True)
```
