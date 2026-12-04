```python
from itertools import combinations, permutations, product
from functools import lru_cache
from collections import Counter

E = tuple(combinations(range(4), 2))
def edge(i,j):
    return E.index(tuple(sorted((i,j))))
star = [tuple(edge(i,j) for i in range(4) if i!=j) for j in range(4)]
relabs = [tuple(edge(p[i],p[j]) for i,j in E) for p in permutations(range(4))]

support_counts = Counter()
for s in range(64):
    seen = {0}
    for _ in range(3):
        for e,(i,j) in enumerate(E):
            if s & (1<<e) and (i in seen or j in seen):
                seen.update((i,j))
    if len(seen)==4:
        support_counts[s.bit_count()] += 1
print("connected clique supports by edge count",dict(sorted(support_counts.items())))

@lru_cache(None)
def private_classes(full):
    masks = [m for m in range(1,full+1) if not m & ~full]
    def good(a,b,c):
        return bool(a & ~(b|c) and b & ~(a|c) and c & ~(a|b))
    third = {(a,b):[c for c in masks if good(a,b,c)] for a in masks for b in masks}
    classes = Counter()
    for a,b in product(masks,repeat=2):
        for c in third[a,b]:
            for f in masks:
                for g in third[a,f]:
                    for h in third[b,f]:
                        if good(c,g,h):
                            m = (a,b,c,f,g,h)
                            classes[min(tuple(m[e] for e in p) for p in relabs)] += 1
    return classes

@lru_cache(None)
def projection(n,sizes,a,b,r):
    # Fix robber label A and guard label B. Row u is the exact bitmask
    # of |B & X| realizable by an exit label X with |A & X| = u.
    caps = (r,a-r,b-r,n-a-b+r)
    rows = [0]*(max(sizes)+1)
    for t,x,y,z in product(*(range(1+min(max(sizes),c)) for c in caps)):
        if t+x+y+z in sizes:
            rows[t+x] |= 1<<(t+y)
    return tuple(rows)

def trap(n,sizes,m):
    # Initially leave i empty, with the cop in j on any endpoint of a
    # ji bridge. On seeing (i,A), that cop crosses; the two others
    # both move inside their respective cliques to the chosen label B.
    for j in range(4):
        for i in range(4):
            if i==j: continue
            escape = m[edge(i,j)]
            guards = 0
            for k in range(4):
                if k not in (i,j):
                    guards |= m[edge(k,j)]
            cert = []
            for a in sizes:
                options = ((b,r) for b in sizes for r in range(max(0,a+b-n),min(a,b)+1))
                for b,r in options:
                    rows = projection(n,sizes,a,b,r)
                    possible = 0
                    for u,row in enumerate(rows):
                        if escape & (1<<u): possible |= row
                    if not possible & ~guards:
                        cert.append((a,b,r,possible))
                        break
                else:
                    break
            else:
                return i,j,cert

for mode,d in product(("uniform","mixed"),(2,3)):
    grouped = {}
    certs = {}
    for n in range(d if mode=="uniform" else 1,6*d+1):
        sizes = (d,) if mode=="uniform" else tuple(range(1,min(d,n)+1))
        feasible = {a:sum(1<<u for u in {u for b in sizes for u in
                         range(max(0,a+b-n),min(a,b)+1)}) for a in sizes}
        full = 0
        for vals in feasible.values(): full |= vals
        w = (1<<full.bit_count())-1
        missing = sum(count*w**e for e,count in support_counts.items() if e<6)
        classes = private_classes(full)
        lackprivate = w**6-sum(classes.values())
        dom = traps = unresolved = 0
        for m,mult in sorted(classes.items()):
            if any(not vals & ~(m[x]|m[y]|m[z])
                   for x,y,z in star for vals in feasible.values()):
                dom += mult
            else:
                t = trap(n,sizes,m)
                if t is None:
                    unresolved += mult
                    print("UNRESOLVED",mode,d,n,m,flush=True)
                else:
                    traps += mult
                    certs.setdefault((m,str(t)),[]).append(n)
        total = sum(count*w**e for e,count in support_counts.items())
        row = (missing,lackprivate,dom,traps,unresolved,total)
        assert sum(row[:-1])==total
        grouped.setdefault(row,[]).append(n)
    print(mode,d,"n -> connected missing-edge / lack-private / dominate / exit-trap / unresolved / connected total")
    for row,ns in grouped.items():
        print((min(ns),max(ns)),row)
    for (m,t),ns in sorted(certs.items()):
        print("mask",m,"n",ns,"trap (i,j,[(|A|,|B|,|A&B|,possible exit-overlap bitmask)])",t)
```
