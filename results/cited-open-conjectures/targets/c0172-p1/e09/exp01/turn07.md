```python
from collections import Counter
from itertools import combinations, permutations, product

# A run x1,...,xr of consecutive low boundary vertices with common high
# neighbor h. Normalize color(h)=3. A missing outside endpoint is an ear;
# a present endpoint is high, adjacent to h, and has color in {0,1,2}.
C = range(3)
ends = (-1, 0, 1, 2)
states = {a: {(x,y,x,(1<<x)|(1<<y)) for x in C for y in C if y != a}
          for a in ends}
seen = {}
r = 2
while True:
    key = tuple(frozenset(states[a]) for a in ends)
    if key in seen:
        print("run-state recurrence repeats: length", r, "equals", seen[key])
        break
    seen[key] = r
    histogram = Counter()
    for a,b in product(ends,repeat=2):
        paths = [(first,m) for prev,last,first,m in states[a] if prev != b]
        assert paths
        extra = sum(1<<j for j in {a,b} if j>=0)
        hub_max = max((m|extra).bit_count() for first,m in paths)
        first_options = {first for first,m in paths}
        histogram[hub_max,len(first_options)] += 1
        assert hub_max == min(3,r+(a>=0)+(b>=0))
        assert len(first_options) >= 2
    print("run length",r,"end-color cases by (max seen by hub,#first colors)",
          dict(sorted(histogram.items())))
    states = {a: {(last,z,first,m|(1<<z)) for prev,last,first,m in rows
                  for z in C if z!=prev} for a,rows in states.items()}
    r += 1

for d in (4,5):
    wheel = Counter(len(set(w)) for w in product(C,repeat=d)
                    if all(w[i-1]!=w[(i+1)%d] for i in range(d)))
    print("all-low wheel rim; hub color fixed",d,dict(sorted(wheel.items())))
    assert wheel[3]

# If v is neither the hub of a nonsingleton run nor adjacent to an
# interior/boundary low pair, its low neighbors have just two possibilities:
# F = isolated in G[low] (freely colorable);
# P = endpoint of a run with v as its outside endpoint (a boundary edge).
# A P occurs only at an end of the link, beside its high hub. Its independent
# list contains >=2 colors other than that hub color; test every 2-sublist.
Q = range(4)
for d in (4,5):
    totals = Counter()
    for cycle in (False,True):
        for part in product("HFP",repeat=d):
            if all(s=="H" for s in part):
                continue
            if any(s=="P" and (cycle or i not in (0,d-1)
                               or part[1 if i==0 else d-2]!="H")
                   for i,s in enumerate(part)):
                continue
            hi = [i for i,s in enumerate(part) if s=="H"]
            lo = [i for i,s in enumerate(part) if s!="H"]
            for values in product(Q,repeat=len(hi)):
                w = dict(zip(hi,values))
                pairs = [(i,i+1) for i in range(d-1)]
                if cycle:
                    pairs.append((d-1,0))
                if any(i in w and j in w and w[i]==w[j] for i,j in pairs):
                    continue
                lists = []
                for i in lo:
                    if part[i]=="F":
                        lists.append([tuple(Q)])
                    else:
                        h = w[1 if i==0 else d-2]
                        lists.append(list(combinations([c for c in Q if c!=h],2)))
                for L in product(*lists):
                    best = max(len(set(values+t)) for t in product(*L))
                    totals["cycle" if cycle else "path",best] += 1
                    assert best>=3, (d,part,w,L)
    print("residual target links degree",d,"cases by maximum palette",
          dict(sorted(totals.items())))

# When a boundary low vertex is adjacent to an interior low vertex they
# have the same two other neighbors p,q. If v=p it sees q and both lows.
pair = Counter()
for p,q in permutations(Q,2):
    colors = [c for c in Q if c not in (p,q)]
    pair[max(len({q,x,y}) for x,y in product(colors,repeat=2))] += 1
print("interior/boundary pair high precolors by max palette",dict(pair))

# A target split across blocks: fix its color 0. Non-bridge blocks already
# supply min(3,local degree) colors, with arbitrary renaming fixing 0.
# Use proper bridges, independently reserving a nonzero color for each end.
def partitions(n,low=1):
    if n==0:
        yield ()
    for i in range(low,n+1):
        for p in partitions(n-i,i):
            yield (i,)+p
for d in (4,5):
    out = {}
    for part in partitions(d):
        if len(part)<2:
            continue
        minima = []
        for flags in product(*[(False,) if t==1 else (False,True) for t in part]):
            orbits = [[set(S) for S in combinations(Q,min(t,3)) if (0 in S)==f]
                      for t,f in zip(part,flags)]
            minima.append(max(len(set.union(*z)) for z in product(*orbits)))
        out[part] = min(minima)
    assert min(out.values())>=3
    print("cut target degree",d,"worst achievable palette by block degrees",out)
```
