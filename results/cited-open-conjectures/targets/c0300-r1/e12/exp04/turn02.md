```python
from functools import cache
from itertools import permutations, product
from collections import Counter

# Seek shorter certificates for the same 625 LP results: five equiprobable
# independent sets, with every vertex in exactly two.
pairs = tuple(m for m in range(32) if m.bit_count() == 2)
dis = {m: tuple(t for t in pairs if not t & m) for m in pairs}
both = {(m,n): tuple(t for t in dis[m] if not t & n) for m,n in product(pairs,repeat=2)}
perms = [{m: sum(1 << p[i] for i in range(5) if m >> i & 1) for m in pairs}
         for p in permutations(range(5))]
initial = tuple((1 << i) | (1 << ((i+2)%5)) for i in range(5))
pentagons = sorted({tuple(f[m] for m in initial) for f in perms})
assert len(pentagons) == sum(all(not s[i] & s[(i+1)%5] for i in range(5))
                             for s in product(pairs,repeat=5))

norm = {}
def canon(s):
    if s not in norm:
        orbit = {tuple(f[m] for m in s) for f in perms}
        rep = min(orbit)
        norm.update((v,rep) for v in orbit)
    return norm[s]

def ears(p):
    for a in dis[p[4]]:
        for b in both[a,p[0]]:
            for c in dis[b]:
                for d in both[c,p[1]]:
                    for e in dis[d]:
                        for f in both[e,p[2]]:
                            yield (p[3],a,c,e,f), (a,b,c,d,e,f)

@cache
def step(s,r):
    return frozenset(canon(k) for k,_ in ears(s[r:]+s[:r]))

@cache
def advance(states,r):
    return frozenset().union(*(step(s,r) for s in states))

cap = {canon(p) for p in product(*(dis[m] for m in initial))}
root = canon(initial)
seed = (0,1,3,0,2)
def witness(r):
    @cache
    def ok(i,s):
        if i == 5:
            return s in cap
        return any(ok(i+1,k) for k in step(s,r[i]))
    if not ok(0,root):
        return None
    cols, p = list(initial), initial
    ports = list(range(5))
    edges = [(i,(i+1)%5) for i in range(5)]
    for i,rot in enumerate(r):
        p = p[rot:]+p[:rot]
        ports = ports[rot:]+ports[:rot]
        p, six = next((k,h) for k,h in ears(p) if ok(i+1,canon(k)))
        a,b,c,d,e,f = range(len(cols),len(cols)+6)
        edges.extend([(ports[4],a),(a,b),(b,ports[0]),(b,c),(c,d),
                      (d,ports[1]),(d,e),(e,f),(f,ports[2])])
        cols.extend(six)
        ports = [ports[3],a,c,e,f]
    cols.extend(next(h for h in pentagons if all(not x&y for x,y in zip(p,h))))
    edges.extend([(35+i,35+(i+1)%5) for i in range(5)])
    edges.extend((ports[i],35+i) for i in range(5))
    assert len(cols)==40 and all(m.bit_count()==2 for m in cols)
    assert len(edges)==60 and all(not cols[u]&cols[v] for u,v in edges)
    return [hex(sum(1<<i for i,m in enumerate(cols) if m>>j&1)) for j in range(5)]

strings = [seed]+[(0,)+s for s in product(range(5),repeat=4) if (0,)+s!=seed]
print("seed five independent-set masks:",witness(seed),flush=True)
sizes, misses = Counter(), []
for r in strings:
    states = frozenset([root])
    for t in r:
        states = advance(states,t)
    sizes[len(states & cap)] += 1
    if not states & cap:
        misses.append(r)
print("number of compatible terminal types -> rotation string count:",sorted(sizes.items()))
print("five-row certificate misses:",len(misses),misses[:4])

# Try to compress the family certificate still further: can a single
# sequence of port types work regardless of which rotation is chosen?
paths = {root:(root,)}
for i in range(5):
    following = {}
    for s,path in sorted(paths.items()):
        targets = set(step(s,0))
        if i:
            for r in range(1,5):
                targets.intersection_update(step(s,r))
        for t in sorted(targets):
            following.setdefault(t,path+(t,))
    paths = following
common = sorted(t for t in paths if t in cap)
print("rotation-independent type chain:",paths[common[0]] if common else None)
```
