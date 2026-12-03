```python
from itertools import combinations, product
from functools import lru_cache
from collections import Counter

E = [(0,1),(2,3),(0,2),(1,3),(0,4),(1,4),(2,4),(3,4),
     (5,0),(5,1),(6,2),(6,3)]
A = sorted(E + [(v,u) for u,v in E])
bits = lambda xs: sum(1 << x for x in xs)
FULL = (1 << len(A)) - 1
rows = [[(j,v) for j,(u,v) in enumerate(A) if u == i] for i in range(7)]

def closure(r,live):
    r = [(a & live) if live >> i & 1 else 0 for i,a in enumerate(r)]
    for k in range(len(r)):
        b = 1 << k
        for i in range(len(r)):
            if r[i] & b:
                r[i] |= r[k]
    return r

def antichain(xs):
    ans = []
    for x in sorted(set(xs), key=lambda x:(x.bit_count(),x)):
        if not any((y & x) == y for y in ans):
            ans.append(x)
    return tuple(ans)

def generate(u,mi,mo,m):
    if u == 7:
        if (mi|mo)&31 == 31 and ((mi&mo)&31).bit_count() == 2:
            ports = [v for v in range(5) if mi & mo & (1<<v)]
            for t,h in (ports,ports[::-1]):
                yield t,h,mi,mo,m
        return
    yield from generate(u+1,mi,mo,m)
    for j,v in rows[u]:
        if (mi>>v&1) or (u>=5 and mi>>u&1) or (v>=5 and mo>>v&1):
            continue
        yield from generate(u+1,mi|1<<v,mo|1<<u,m|1<<j)

P = []
raw = 0
for t,h,mi,mo,missing in generate(0,0,0,0):
    raw += 1
    r = [bits(v for j,v in row if not missing>>j&1) for row in rows]
    # Two local deletions: all three outside private bags are strong,
    # and are joined via the two undamaged outside gates. This contraction
    # is exact, including the case in which all local exits are lost.
    q = r+[bits([5,6,h])]
    for v in [5,6,t]:
        q[v] |= 128
    for s in combinations(range(7),2):
        live = 255 ^ bits(s)
        c = closure(q,live)
        if any((c[i] | 1<<i) != live for i in range(8) if live>>i&1):
            break
    else:
        P.append((t,h,mi,mo,missing,r))
print("patterns raw/retained",raw,len(P),flush=True)

def signature(r,term):
    return bits(4*i+j for i,u in enumerate(term) for j,v in enumerate(term)
                if i!=j and r[u]>>v&1)

@lru_cache(None)
def bag(d,dl,dr):
    # All possible external-bag transfer relations after exactly d private
    # deletions and the specified gate deletions; discard dominated relations.
    masks = set()
    for t,h,mi,mo,m,r in P:
        for s in combinations(range(5),d):
            live = 127 ^ (bits(s) | dl<<5 | dr<<6)
            masks.add(signature(closure(r,live),(t,h,5,6)))
    return antichain(masks)

# Four terminals per bag, numbered t,h,left gate,right gate;
# shared gates have identical global labels.
terms = [(2*i,2*i+1,8+(i-1)%4,8+i) for i in range(4)]
@lru_cache(None)
def mapped(i,m):
    p = terms[i]
    return tuple((p[a],p[b]) for a in range(4) for b in range(4) if m>>(4*a+b)&1)

@lru_cache(None)
def outside(ext,dead):
    # No arcs from bag 0 itself. Its missing terminals are encoded by dead.
    # A deleted external repair endpoint with no bag arcs can safely retain
    # its single incident repair: it cannot be internal to a terminal path.
    term = terms[0]
    live = 4095 ^ bits(v for j,v in enumerate(term) if dead>>j&1)
    fixed = [0]*12
    for i in range(4):
        fixed[2*i] |= 1 << (2*((i+2)%4)+1)
    possibles = set()
    for d1,d2,d3 in product(range(ext+1),repeat=3):
        for g1,g2 in product(range(2),repeat=2):
            if d1+d2+d3+g1+g2 != ext:
                continue
            rel = (bag(d1,(dead>>3)&1,g1),bag(d2,g1,g2),bag(d3,g2,(dead>>2)&1))
            for triple in product(*rel):
                r = fixed.copy()
                for i,m in enumerate(triple,1):
                    for u,v in mapped(i,m):
                        r[u] |= 1<<v
                possibles.add(signature(closure(r,live),term))
    return antichain(possibles)

@lru_cache(None)
def witness_masks(t,h):
    term = (t,h,5,6)
    result = set()
    for d in range(3):
        for s in combinations(range(7),d):
            dead = bits(i for i,v in enumerate(term) if v in s)
            rel = outside(2-d,dead)
            live = 127 ^ bits(s)
            x = (live-1) & live
            while x:
                y = live ^ x
                # Ignore a cut if a path in the exterior already crosses it.
                forbidden = bits(4*i+j for i,u in enumerate(term) if x>>u&1
                                 for j,v in enumerate(term) if y>>v&1)
                if any(not (m & forbidden) for m in rel):
                    result.add(bits(j for j,(u,v) in enumerate(A) if x>>u&1 and y>>v&1))
                x = (x-1) & live
    return tuple(result)

hist = Counter()
best = {}
for t,h,mi,mo,missing,r in P:
    sel = FULL ^ missing
    prot = 0
    for m in witness_masks(t,h):
        a = m & sel
        if a and a & (a-1) == 0:
            prot |= a
    def types(g):
        return [1] if mi>>g&1 else [0] if mo>>g&1 else [0,1]
    for ql,qr in product(types(5),types(6)):
        Q = ((mi&31)&~(1<<h)) | ql<<5 | qr<<6
        heavy = bits(j for j,(u,v) in enumerate(A)
                     if (sel>>j)&(Q>>u)&1 and not (Q>>v)&1)
        m = heavy & ~prot
        n = m.bit_count()
        hist[n] += 1
        key = ((ql,((mi|mo)>>5)&1),(qr,((mi|mo)>>6)&1))
        rec = (n,t,h,missing,Q,m)
        if key not in best or rec < best[key]:
            best[key] = rec

print("strengthened per-bag dispensability bounds",sorted(hist.items()))
states = list(product(range(2),repeat=2))
ans = None
for cyc in product(states,repeat=4):
    keys = [((cyc[i-1][0],1-cyc[i-1][1]),cyc[i]) for i in range(4)]
    if all(k in best for k in keys):
        rec = [best[k] for k in keys]
        item = (sum(x[0] for x in rec),cyc,rec)
        if ans is None or item < ans:
            ans = item
print("cyclic lower bound and minimizing records",ans,flush=True)

def verify(rec):
    adj = [0]*24
    ports = []
    for i,(_,t,h,missing,Q,m) in enumerate(rec):
        p = [6*i+j for j in range(5)]+[6*((i-1)%4)+5,6*i+5]
        for j,(u,v) in enumerate(A):
            if not missing>>j&1:
                adj[p[u]] |= 1<<p[v]
        ports.append((p[t],p[h]))
    repairs = [(u,ports[(i+2)%4][1]) for i,(u,h) in enumerate(ports)]
    for u,v in repairs:
        adj[u] |= 1<<v
    full = (1<<24)-1
    dels = [bits(s) for d in range(3) for s in combinations(range(24),d)]
    def reach(u,live):
        seen = fringe = 1<<u
        while fringe:
            b = fringe & -fringe
            add = adj[b.bit_length()-1] & live & ~seen
            seen |= add
            fringe = (fringe ^ b) | add
        return seen
    def strong(s):
        live = full ^ s
        return all(reach(u,live)==live for u in range(24) if live>>u&1)
    passes = sum(strong(s) for s in dels)
    print("adjacency masks",adj)
    print("degrees",Counter((a.bit_count(),sum(b>>v&1 for b in adj)) for v,a in enumerate(adj)))
    print("strong deletions",passes,"/",len(dels))
    if passes != len(dels):
        return
    disp = []
    for u,a in enumerate(adj):
        for v in range(24):
            if not a>>v&1:
                continue
            adj[u] ^= 1<<v
            if all(reach(u,full^s)>>v&1 for s in dels if not s & ((1<<u)|(1<<v))):
                disp.append((u,v))
            adj[u] ^= 1<<v
    print("dispensable",len(disp),disp)
    for i,(u,v) in enumerate(repairs):
        s = (1<<(6*((i-1)%4)+5)) | (1<<(6*i+5))
        x = 31<<(6*i)
        crossing = [(w,z) for w in range(24) if x>>w&1 for z in range(24)
                    if adj[w]>>z&1 and not (s|x)>>z&1]
        assert crossing == [(u,v)]
    print("gate certificates",repairs)

verify(ans[2])
```
