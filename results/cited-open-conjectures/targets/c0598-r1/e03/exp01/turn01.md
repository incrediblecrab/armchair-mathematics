```python
from itertools import combinations, permutations, product
from collections import Counter, defaultdict

# 0..7 = a,b,c,z,r,A,B,C, with A=w_a, B=w_b, C=w_c.
base = [(0,1),(1,2),(2,3),(3,4),(0,5),(1,6),(2,7),(4,5),(4,6),(4,7)]
opt = [(5,6),(5,7),(6,7)]
def graph(mask):
    g = [0]*8
    for u,v in base + [e for i,e in enumerate(opt) if mask>>i & 1]:
        g[u] |= 1<<v
        g[v] |= 1<<u
    return tuple(g)

def bits(m):
    while m:
        b = m & -m
        yield b.bit_length()-1
        m -= b

def paths6(g):
    out = []
    def walk(p,avail):
        if len(p)==6:
            if p[0]<p[-1]:
                out.append(tuple(p))
            return
        v = p[-1]
        for w in bits(g[v] & avail):
            walk(p+[w], avail & ~g[v] & ~(1<<w))
    for v in range(len(g)):
        walk([v], ((1<<len(g))-1) ^ (1<<v))
    return out

# A new induced P6 contains the fresh vertex plus exactly five old ones.
# Index all forbidden fresh-vertex signatures on ordered five-subsets.
pairs5 = list(combinations(range(5),2))
bad = defaultdict(set)
for p in permutations(range(6)):
    if p[0] > p[-1]:
        continue
    e = {tuple(sorted(t)) for t in zip(p,p[1:])}
    old = sum(1<<i for i,t in enumerate(pairs5) if t in e)
    sig = sum(1<<i for i in range(5) if (i,5) in e)
    bad[old].add(sig)

def extensions(g):
    n = len(g)
    forbidden = set()
    for s in combinations(range(n),5):
        old = sum(1<<i for i,(u,v) in enumerate(pairs5) if g[s[u]]>>s[v]&1)
        if old not in bad:
            continue
        outside = ((1<<n)-1) ^ sum(1<<v for v in s)
        for sig in bad[old]:
            fixed = sum(1<<s[j] for j in bits(sig))
            t = outside
            while True:
                forbidden.add(fixed|t)
                if not t:
                    break
                t = (t-1)&outside
    return [m for m in range(1<<n) if m not in forbidden]

def add(g,m):
    n=len(g)
    return tuple(row | (((m>>v)&1)<<n) for v,row in enumerate(g)) + (m,)

def moves(g,cops):
    return sorted({tuple(sorted(x)) for x in product(*(tuple(bits(g[v]|(1<<v))) for v in cops))})

def choices(g,ext,cops,r):
    occ = sum(1<<v for v in set(cops))
    blocked = occ
    for v in cops:
        blocked |= g[v]
    existing = (g[r]|(1<<r)) & ~blocked
    fresh = [m for m in ext if m>>r&1 and not m&occ]
    return tuple(bits(existing)),fresh

seeds = {}
for mask in range(8):
    g=graph(mask)
    paths=paths6(g)
    print("mask",mask,"induced P6 count",len(paths),"first",next(iter(paths),None))
    if paths:
        continue
    seeds[mask]=g
    ext=extensions(g)
    assert set(ext)=={m for m in range(256) if not paths6(add(g,m))}
    print("  legal one-vertex types",len(ext))
    for name,c,r in [('root',(0,1,2),4),('A',(1,2,3),5),('B',(0,2,3),6),('C',(0,1,3),7)]:
        results=[]
        for d in moves(g,c):
            ex,fr=choices(g,ext,d,r)
            results.append((len(ex)+len(fr),len(ex),d,ex,tuple(fr)))
        results.sort()
        print(" ",name,"moves",len(results),"no possible reply",sum(t[0]==0 for t in results),
              "require fresh",sum(t[1]==0 for t in results),
              "three tightest (total,old,D,old replies,fresh masks)",results[:3])
```
