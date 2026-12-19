```python
from itertools import combinations
from collections import Counter, deque
import numpy as np

def bits(m):
    while m:
        b = m & -m
        yield b.bit_length()-1
        m ^= b

def paths(G):
    full = (1<<len(G))-1
    counts, holes = [0]*7, set()
    def dfs(s,v,free,used,k):
        counts[k] += 1
        if k>=3:
            for z in bits(G[v] & G[s] & ~used):
                if not G[z] & (used ^ (1<<s) ^ (1<<v)):
                    holes.add(used | (1<<z))
        if k<6:
            for w in bits(free & G[v]):
                dfs(s,w,free & ~G[v],used | (1<<w),k+1)
    for s in range(len(G)):
        dfs(s,s,full ^ (1<<s),1<<s,1)
    return counts, sorted(h for h in holes if h.bit_count()<=6)

def cover(N,h):
    r = 0
    for i in bits(h):
        r |= N[i]
    return r

def analysis(G, verbose=False):
    n = len(G)
    full = (1<<n)-1
    N = [g|1<<i for i,g in enumerate(G)]
    if any(N[i]|N[j]|N[k]==full for i,j,k in combinations(range(n),3)):
        return 'dominating triple'
    pc,H = paths(G)
    if pc[6]:
        return 'induced P6'
    B = None
    for t in range(4,n+1):
        for sub in combinations(range(n),t):
            h = sum(1<<i for i in sub)
            if cover(N,h)!=full:
                continue
            # A spanning biclique exists exactly when the induced complement disconnects.
            f = seen = 1<<sub[0]
            while f:
                nxt = 0
                for i in bits(f):
                    nxt |= ~N[i]
                f = h & nxt & ~seen
                seen |= f
            if seen!=h:
                B = (sub,tuple(bits(seen)),tuple(bits(h^seen)))
                break
        if B:
            break
    assert B
    tri = {i for i in range(n) if any(G[j]&G[i] for j in bits(G[i]))}
    if not any(i in tri for i in B[0]) and not verbose:
        return 'first minimum biclique triangle-free'
    paw = next((sub for sub in combinations(range(n),4)
                if (h:=sum(1<<i for i in sub)) and cover(N,h)==full and
                sorted((G[i]&h).bit_count() for i in sub)==[1,2,2,3]),None)
    rim = next((h for h in H if h.bit_count()==6 and cover(N,h)==full),None)
    hist = Counter()
    fail = None
    for v in range(n):
        live = full ^ N[v]
        for a in range(n):
            safe = live & ~N[a]
            target = 0
            for h in H:
                if h & ~safe == 0:
                    target |= h
            f = reached = target
            for d in range(5):
                hist[d] += f.bit_count()
                f = (cover(N,f) & live) & ~reached
                reached |= f
            assert not f
            if live & ~reached:
                hist[-1] += (live & ~reached).bit_count()
                if fail is None:
                    fail = (v,next(bits(live & ~reached)),a)
    if verbose:
        print('order',n,'minimum biclique',B,'triangle vertices',len(tri),
              'dominating paw,C6',paw,rim,'oriented path counts',pc[1:],
              'hole counts',sorted(Counter(h.bit_count() for h in H).items()),
              'all marked triples shortest distances',sorted(hist.items()),
              'first failure',fail,flush=True)
    return ('passes' if not hist[-1] else 'fails',bool(tri),bool(paw),rim is not None)

def cayley(mask):
    return [sum(1<<(i^j) for j in bits(mask)) for i in range(16)]

# Enumerate all binary Cayley branches on 16 vertices up to invertible
# linear relabeling, with any triangle incidence and any biclique shores.
gens = []
for i in range(4):
    for j in range(4):
        if i!=j:
            gens.append([x ^ (((x>>i)&1)<<j) for x in range(16)])
seen = set()
out = Counter()
passing = []
for mask in range(0,1<<16,2):
    if mask in seen:
        continue
    orbit = [mask]
    seen.add(mask)
    for h in orbit:
        for perm in gens:
            k = sum(1<<perm[j] for j in bits(h))
            if k not in seen:
                seen.add(k)
                orbit.append(k)
    G = cayley(mask)
    q = [0]
    for i in q:
        for j in bits(G[i]):
            if j not in q:
                q.append(j)
    if len(q)<16:
        out['disconnected'] += 1
        continue
    status = analysis(G)
    out[status] += 1
    if isinstance(status,tuple) and status[0]=='passes':
        passing.append(mask)
print('Cayley branch orbit outcomes:',out,'passing masks',passing,flush=True)
for mask in passing:
    print('connection set',list(bits(mask)))
    analysis(cayley(mask),True)

# Can simultaneous obligations already be witnessed by a single completion
# of the externally triangulated square branch using true, not false, twins?
base = cayley(sum(1<<d for d in (1,2,4,8,15)))
for copies in (1,2):
    G = [sum(1<<j for j in range(16*copies) if i!=j and
             (i//copies==j//copies or base[i//copies]>>(j//copies)&1))
         for i in range(16*copies)]
    print('Clebsch clique fiber size',copies,flush=True)
    analysis(G,True)
```
