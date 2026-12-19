```python
from itertools import combinations, permutations
from collections import Counter

E = 255
def mask(xs):
    return sum(1 << (i-1) for i in xs)
def labels(s):
    return ''.join(str(i) for i in range(1,9) if s & (1 << (i-1)))
fano = {mask((i,j,i^j)) for i,j in combinations(range(1,8),2)}
def primal(s):
    return 2 if s in fano else min(3,s.bit_count())
rk = [s.bit_count()-3+primal(E^s) for s in range(256)]
cl = [s | sum(1<<j for j in range(8)
              if not s & (1<<j) and rk[s | (1<<j)] == rk[s])
      for s in range(256)]
flats = [s for s in range(256) if cl[s] == s]
planes = [s for s in flats if rk[s] == 3]
print("flat counts by rank:", sorted(Counter(rk[s] for s in flats).items()))

group = []
for u,v,w in permutations(range(1,8),3):
    if w == u^v:
        continue
    p = [(u if i&1 else 0) ^ (v if i&2 else 0) ^ (w if i&4 else 0)
         for i in range(1,8)] + [8]
    group.append([mask(p[j] for j in range(8) if s & (1<<j))
                  for s in range(256)])
triples = {t for t in combinations(planes,3)
           if all(rk[x|y] == 5 for x,y in combinations(t,2))}
left = triples.copy()
reps = []
while left:
    t = min(left)
    orbit = {tuple(sorted(g[x] for x in t)) for g in group}
    assert orbit <= left
    reps.append((t,len(orbit)))
    left -= orbit
assert len(group) == 168 and sum(n for t,n in reps) == len(triples)
print("spanning triples / orbits:",len(triples),len(reps))

outcomes = Counter()
weighted = Counter()
survivors = []
for t,n in reps:
    anchors = []
    for A in flats:
        X = tuple(A & R for R in t)
        if max(rk[x] for x in X) > 2:
            continue
        G = tuple(cl[A | R] for R in t)
        if all((g & h) == A for g,h in combinations(G,2)):
            anchors.append((A,X))
    assert anchors
    weak = [(A,X) for A,X in anchors if min(rk[x] for x in X) < 2]
    if weak:
        kind = 'excluded: empty meet' if any(0 in X for A,X in weak) else 'excluded: point meet'
    else:
        kind = 'survives all anchor meet tests'
        forced = sorted({x for A,X in anchors for x in X})
        survivors.append((t,n,anchors,forced))
    outcomes[kind] += 1
    weighted[kind] += n
print("all-anchor outcomes (orbits, labelled triples):",
      {k:(outcomes[k],weighted[k]) for k in outcomes})
for t,n,anchors,forced in survivors:
    print("triple", tuple(map(labels,t)), "orbit", n,
          "anchors", [labels(A) for A,X in anchors],
          "forced lines", list(map(labels,forced)))
```
