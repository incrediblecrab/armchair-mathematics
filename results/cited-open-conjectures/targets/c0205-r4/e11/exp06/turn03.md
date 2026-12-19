```python
from itertools import combinations, product
from collections import Counter
from math import factorial, prod

n = 18
V = range(n)
F = (1 << n) - 1
cycle = {(u,(u+d)%n) for u in V for d in (-1,1)}
def perm(s):
    return [6*(u//6)+(u%6+2*s[u//6])%6 for u in V]

intervals = []
for a,b in combinations(V,2):
    x = (1<<b)-(1<<(a+1))
    y = F ^ x ^ (1<<a) ^ (1<<b)
    if x and y:
        intervals.extend(((x,y),(y,x)))
assert len(intervals)==270
cuts = None
for s in product((-1,1), repeat=3):
    p = perm(s)
    empty = {(x,y) for x,y in intervals
             if not any((x>>u & 1) and (y>>p[u] & 1) for u in V)}
    if cuts is None:
        cuts = empty
    assert empty==cuts
assert len(cuts)==24
cuts = sorted(cuts)

# For the matching-only test, the four interior vertices of each block
# have identical cut signatures and identical allowed partner types.
groups = []
for b in range(3):
    groups.extend([(6*b,),tuple(range(6*b+1,6*b+5)),(6*b+5,)])
g = range(len(groups))
for vs in groups:
    for x,y in cuts:
        assert len({(x>>u & 1,y>>u & 1) for u in vs})==1
def allowed(u,v):
    return u//6!=v//6 and (u,v) not in cycle
targets = []
for i in g:
    row = []
    for j in range(i+1,len(groups)):
        flags = {allowed(u,v) for u in groups[i] for v in groups[j]}
        assert len(flags)==1
        if True in flags:
            row.append(j)
    targets.append(row)
cap = list(map(len,groups))
numerator = prod(factorial(k) for k in cap)
def types(i, edges, denominator):
    if i==len(groups):
        yield tuple(edges),numerator//denominator
        return
    js = targets[i]
    def fill(a,left,den):
        if not left:
            yield from types(i+1,edges,den)
            return
        if a==len(js) or left>sum(cap[j] for j in js[a:]):
            return
        j = js[a]
        for k in range(min(left,cap[j])+1):
            cap[j] -= k
            edges.extend([(i,j)]*k)
            yield from fill(a+1,left-k,den*factorial(k))
            if k:
                del edges[-k:]
            cap[j] += k
    yield from fill(0,cap[i],denominator)

# Bit o (0<=o<512) denotes the orientation obtained by reversing those
# of the nine canonical undirected edges whose indices are set in o.
ALL = (1<<512)-1
flip = [sum(1<<o for o in range(512) if o>>j & 1) for j in range(9)]
def stats(es):
    avail = [iter(vs) for vs in groups]
    edges = [(next(avail[i]),next(avail[j])) for i,j in es]
    assert len({v for e in edges for v in e})==18
    valid = ALL
    protected = [0]*9
    for x,y in cuts:
        crossing = []
        hit = multi = 0
        for j,(u,v) in enumerate(edges):
            if (x>>u & 1) and (y>>v & 1):
                f = ALL ^ flip[j]
            elif (x>>v & 1) and (y>>u & 1):
                f = flip[j]
            else:
                f = 0
            crossing.append(f)
            multi |= hit & f
            hit |= f
        valid &= hit
        if not valid:
            return [0]*10, edges
        unique = hit & ~multi
        for j,f in enumerate(crossing):
            protected[j] |= f & unique
    by = [valid]
    for f in protected:
        by = [(w & ~f) | (v & f) for w,v in zip(by+[0],[0]+by)]
    assert sum(w.bit_count() for w in by)==valid.bit_count()
    return by,edges

hist = Counter()
shapes = labeled = 0
best = -1
for es,weight in types(0,[],1):
    by,edges = stats(es)
    shapes += 1
    labeled += weight
    for h,w in enumerate(by):
        if w:
            hist[h] += weight*w.bit_count()
            if h>best:
                best = h
                o = (w & -w).bit_length()-1
                attainer = [e[::-1] if o>>j & 1 else e for j,e in enumerate(edges)]

# Independent labeled count by the first unmatched actual vertex.
from functools import lru_cache
@lru_cache(None)
def count(U):
    if not U: return 1
    b = U & -U
    u = b.bit_length()-1
    return sum(count(U^b^(1<<v)) for v in V if U>>v & 1 and allowed(u,v))
assert labeled == count(F)
print("sign vectors",8,"oriented interval cuts",len(intervals),
      "common permutation-empty cuts",len(cuts),"matching types",shapes)
print("per sign: undirected labeled",labeled,"oriented",512*labeled,
      "strongly 3-connected",sum(hist.values()),"not strongly 3-connected",
      512*labeled-sum(hist.values()))
print("connected histogram by number of critical matching arcs",sorted(hist.items()))
print("maximum",best,"attainer",attainer)

def replay(p,M):
    A = cycle | set(enumerate(p)) | set(M)
    adj,rev = [0]*n,[0]*n
    for u,v in A:
        adj[u] |= 1<<v
        rev[v] |= 1<<u
    def reach(r,U,G):
        seen = todo = 1<<r
        while todo:
            b = todo & -todo
            todo ^= b
            a = G[b.bit_length()-1] & U & ~seen
            todo |= a
            seen |= a
        return seen
    Ss = [(s,F^sum(1<<u for u in s)) for h in range(3) for s in combinations(V,h)]
    for s,U in Ss:
        r = (U & -U).bit_length()-1
        assert reach(r,U,adj)==reach(r,U,rev)==U
    cert = {}
    for u,v in sorted(A):
        adj[u] ^= 1<<v
        for s,U in Ss:
            if u not in s and v not in s and not (reach(u,U,adj)>>v & 1):
                cert[u,v]=s
                break
        adj[u] ^= 1<<v
    degrees = Counter((rev[u].bit_count(),adj[u].bit_count()) for u in V)
    assert len(cert.keys() & set(M))==best
    print("BFS replay permutation",p,"degrees (in,out)",sorted(degrees.items()),
          "connected deletions",len(Ss),"critical (matching,perm,cycle)",
          [len(cert.keys() & t) for t in (set(M),set(enumerate(p)),cycle)],
          "matching separators",{e:cert.get(e) for e in M})
    if len(cert)==len(A):
        print("CANDIDATE",p,M,sorted(cert.items()))
for signs in ((1,1,1),(1,1,-1)):
    replay(perm(signs),attainer)
```
