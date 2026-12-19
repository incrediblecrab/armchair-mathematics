```python
from itertools import combinations, product
from collections import Counter
import os, tempfile, pickle, shutil

work = tempfile.mkdtemp(prefix="bipyramid-k2-")
colors = [sum(1 << i for i in p) for p in combinations(range(5), 2)]
D = (1, 2, 3)
def metric(t):
    return 2 * max(t) <= sum(t) <= 7
def compatible(x, y, d):
    return d-1 <= 2-(x & y).bit_count() <= d
def orbit(xs):
    return tuple(sorted(sum(((x >> i) & 1) << j for j, x in enumerate(xs))
                        for i in range(5)))
def orbit_table(n):
    ids, reps, lookup = {}, [], {}
    for xs in product(colors, repeat=n):
        sig = orbit(xs)
        if sig not in ids:
            ids[sig] = len(reps)
            reps.append(xs)
        lookup[xs] = ids[sig]
    return reps, lookup

T, ti = orbit_table(3)
Q, qi = orbit_table(4)
tri = [t for t in product(D, repeat=3) if metric(t)]
# Triangle edge order (01,02,12); spoke order (03,13,23).
children = {t: [] for t in tri}
for i,j,h in tri:
    for x,y,z in product(D, repeat=3):
        ch = ((i,x,y), (j,x,z), (h,y,z))
        if all(metric(c) for c in ch):
            children[i,j,h].append(ch)

good = {t: {n for n,(a,b,c) in enumerate(T)
            if all(compatible(x,y,d) for (x,y),d in zip(((a,b),(a,c),(b,c)),t))}
        for t in tri}
rounds = []
while True:
    rounds.append(sum(map(len,good.values())))
    ng = {}
    for t in tri:
        ng[t] = set()
        for n in good[t]:
            a,b,c = T[n]
            ext = [(ti[a,b,v], ti[a,c,v], ti[b,c,v]) for v in colors]
            if all(any(p in good[s] and q in good[u] and r in good[w]
                       for p,q,r in ext) for s,u,w in children[t]):
                ng[t].add(n)
    if ng == good:
        break
    good = ng

sp = list(product(D, repeat=2))
# close[s,t,r] is an orbit mask for (apex0,apex1,first,last).
# step[s,t,r][i] is the output mask when first is retained, last
# is forgotten, and a new last with spokes t is attached at rim type r.
close, step = {}, {}
for s,(i,j) in enumerate(sp):
    for t,(x,y) in enumerate(sp):
        for r in D:
            u, v = good.get((i,x,r),set()), good.get((j,y,r),set())
            close[s,t,r] = sum(1 << n for n,(a,b,f,l) in enumerate(Q)
                               if ti[a,f,l] in u and ti[b,f,l] in v)
            row = []
            for a,b,f,l in Q:
                m = 0
                for c in colors:
                    if ti[a,l,c] in u and ti[b,l,c] in v:
                        m |= 1 << qi[a,b,f,c]
                row.append(m)
            step[s,t,r] = row

with open(os.path.join(work,"pal.pkl"),"wb") as fp:
    pickle.dump((sp,close,step,Q,colors), fp)
print("work",work,"C++",shutil.which("g++") or shutil.which("clang++"))
print("ordered triangle/tetra metrics",len(tri),sum(map(len,children.values())))
print("triple/quadruple palette orbits",len(T),len(Q))
print("total surviving metric-orbit pairs per round",rounds)
print("fixed point: #orbits -> #ordered triangle metrics",sorted(Counter(map(len,good.values())).items()))
print("nonempty two-face masks",sum(bool(v) for v in close.values()),"of",len(close))
```
