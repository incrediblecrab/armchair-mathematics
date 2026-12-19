```python
from functools import cache
from itertools import combinations, permutations
from collections import Counter, defaultdict

@cache
def ops(n, red):
    out = []
    for m in range(1, 1 << (n-1)):
        if m.bit_count() not in red:
            continue
        cuts = [0]+[i+1 for i in range(n-1) if not (m>>i)&1]+[n]
        bs = tuple((a,b) for a,b in zip(cuts,cuts[1:]) if b>a+1)
        ix = list(range(n))
        for a,b in bs:
            ix[a:b] = reversed(ix[a:b])
        out.append((m,tuple(ix),bs))
    return out

def asc(p):
    return sum(1<<i for i in range(len(p)-1) if p[i]<p[i+1])

@cache
def inner(planes):
    start,goal,allowed = [],[],0
    for sizes in planes:
        a=len(start)
        for j,s in enumerate(sizes):
            start += [j]*s
        for j in reversed(range(len(sizes))):
            goal += [j]*sizes[j]
        allowed |= ((1<<(len(start)-a-1))-1)<<a
    goal=tuple(goal)
    @cache
    def search(p):
        if p==goal:
            return True
        A=asc(p)&allowed
        return any(search(tuple(p[i] for i in ix))
                   for m,ix,_ in ops(len(p),(2,)) if A&m==m)
    return search(tuple(start))

# With every reduction equal to two, a direction covers exactly two pairs
# or the three pairs on a triple. Since 45 is odd, at least one triple exists.
# Anchor that triple. Positions 3 and 4 (zero-based) are mirror-equivalent.
w=(1,1,1,1,3,1,1,1)
heavy=w.index(3)
start=tuple(range(8))
goal=start[::-1]

@cache
def live(p):
    if p==goal:
        return (1,())
    branches=[]
    for m,ix,bs in ops(8,(2,4)):
        if asc(p)&m!=m:
            continue
        blocks=tuple(p[a:b] for a,b in bs)
        planes=tuple(sorted(tuple(w[i] for i in b) for b in blocks))
        if not inner(planes):
            continue
        q=tuple(p[i] for i in ix)
        if live(q)[0]:
            branches.append((q,blocks))
    return sum(live(q)[0] for q,_ in branches),tuple(branches)

def paths(p,path):
    if p==goal:
        yield tuple(path)
    else:
        for q,b in live(p)[1]:
            yield from paths(q,path+[b])

def blockmask(b):
    return sum(1<<i for i in b)
def encode(events):
    return tuple(sorted(tuple(sorted(blockmask(b) for b in ev)) for ev in events))

raw={}
for path in paths(start,[]):
    raw.setdefault(encode(path),path)

# Refine site colors by their incidences, then minimize over relabelings
# inside equal-color classes. A block denotes an unoriented occupied line;
# order data are retained separately in one actual sweep per incidence type.
def canonical(path):
    colors=tuple(int(i==heavy) for i in range(8))
    while True:
        sig=[]
        for i in range(8):
            desc=[]
            for event in path:
                bs=[tuple(sorted(colors[j] for j in b)) for b in event]
                own=next((k for k,b in enumerate(event) if i in b),None)
                desc.append((bs[own] if own is not None else (),
                             tuple(sorted(bs))))
            sig.append((colors[i],tuple(sorted(desc))))
        pal={v:k for k,v in enumerate(sorted(set(sig)))}
        c=tuple(pal[s] for s in sig)
        if c==colors:
            break
        colors=c
    groups=[tuple(i for i,v in enumerate(c) if v==k) for k in sorted(set(c))]
    order=[i for g in groups for i in g]
    best=None
    def rec(k,mp):
        nonlocal best
        if k==len(groups):
            code=(mp[heavy],encode([[[mp[j] for j in b] for b in ev] for ev in path]))
            if best is None or code<best:
                best=code
            return
        g=groups[k]
        for perm in permutations(order.index(g[0])+i for i in range(len(g))):
            rec(k+1,{**mp,**dict(zip(g,perm))})
    rec(0,{})
    return best

classes=defaultdict(list)
for path in raw.values():
    classes[canonical(path)].append(path)
print("triple anchor position 4: paths",live(start)[0],"distinct labeled incidences",len(raw),
      "unlabeled incidence types",len(classes))
for k,vs in enumerate(classes.values()):
    print(k,"labeled count",len(vs),"representative (sites 0..7, triple at 4)",
          " ".join("/".join("".join(map(str,b)) for b in e) for e in vs[0]))
```
