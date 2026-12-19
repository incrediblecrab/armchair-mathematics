```python
from itertools import combinations, combinations_with_replacement, permutations, product
from collections import Counter
import pickle, tempfile, os

def add(g, m):
    b = 1 << len(g)
    return tuple(x | (b if m >> i & 1 else 0) for i,x in enumerate(g)) + (m,)

def p6(g):
    def dfs(v, avail, k):
        opts = g[v] & avail
        if k == 5:
            return bool(opts)
        avail &= ~g[v]
        while opts:
            b = opts & -opts
            opts ^= b
            if dfs(b.bit_length()-1, avail, k+1):
                return True
        return False
    return any(dfs(i, ((1 << len(g))-1) ^ (1 << i), 1) for i in range(len(g)))

def bits(m):
    while m:
        b = m & -m
        m ^= b
        yield b.bit_length()-1

def trace(g):
    n = len(g)
    full = (1 << n)-1
    N = [x | 1<<i for i,x in enumerate(g)]
    C = list(combinations_with_replacement(range(n), 3))
    S = [full & ~(N[i]|N[j]|N[k]) for i,j,k in C]
    if 0 in S:
        return 0
    idx = {c:i for i,c in enumerate(C)}
    moves = [sorted({idx[tuple(sorted(t))] for t in product(*(bits(N[i]) for i in c))})
             for c in C]
    for rnd in range(1, n*len(C)+2):
        dil = [0]*len(C)
        for i,s in enumerate(S):
            for v in bits(s):
                dil[i] |= N[v]
        new = []
        for s,mv in zip(S,moves):
            for j in mv:
                s &= dil[j]
                if not s:
                    return rnd
            new.append(s)
        if new == S:
            return -1
        S = new

def generate(h):
    full = (1 << h)-1
    base = add(add(tuple((1<<((i-1)%h))|(1<<((i+1)%h)) for i in range(h)),0),1<<h)
    maps = [tuple(sum(1<<((sg*i+j)%h) for i in bits(m)) for m in range(1<<h))
            for sg in (-1,1) for j in range(h)]
    anchors = (2,3,1,3)
    colors = {m:tuple(c for c in range(4) if not p6(add(base, m|(anchors[c]<<h))))
              for m in range(1,full+1)}
    usable = [m for m in colors if colors[m]]
    def covers(ms=(), u=0, start=0):
        if u == full:
            if all(ms <= tuple(sorted(g[m] for m in ms)) for g in maps):
                yield ms
            return
        for j in range(start,len(usable)):
            m = usable[j]
            if not (m & ~u):
                continue
            ls = ms+(m,)
            for i,t in enumerate(ls):
                priv = t
                for k,other in enumerate(ls):
                    if k != i:
                        priv &= ~other
                if not priv:
                    break
            else:
                yield from covers(ls,u|m,j+1)
    for ms in covers():
        n = len(ms)
        perms = {tuple(ms.index(g[m]) for m in ms)
                 for g in maps if {g[m] for m in ms} == set(ms)}
        pairs = list(combinations(range(n),2))
        for cs in product(*(colors[m] for m in ms)):
            ims = [(tuple(cs[i]^s for i in p),p) for p in perms for s in (0,2)]
            if any(im<cs for im,p in ims):
                continue
            stab = [p for im,p in ims if im==cs]
            def extend(g,j,E):
                if j == n:
                    ecode = tuple(E[i,k] for i,k in pairs)
                    if all(ecode <= tuple(E[tuple(sorted((p[i],p[k])))] for i,k in pairs)
                           for p in stab):
                        yield h,cs,g
                    return
                force = sum(1<<i for i in range(j) if cs[i]//2 != cs[j]//2)
                for a in range(1<<j):
                    if a & force != force:
                        continue
                    ng = add(g,ms[j]|(anchors[cs[j]]<<h)|(a<<(h+2)))
                    if not p6(ng):
                        yield from extend(ng,j+1,{**E,**{(i,j):(a>>i)&1 for i in range(j)}})
            yield from extend(base,0,{})

seeds = []
for h in (4,5,6):
    tally = Counter()
    for _,cs,g in generate(h):
        t = trace(g)
        tally[len(cs),t] += 1
        seeds.append((h,cs,g))
    print("rim",h,"(number of witnesses, first empty unrestricted 3-cop round):",
          sorted(tally.items()),flush=True)
d = tempfile.mkdtemp(prefix="biclique-",dir=".")
with open(os.path.join(d,"seeds.pkl"),"wb") as f:
    pickle.dump(seeds,f)
print("saved",len(seeds),"seeds in",d,flush=True)
```
