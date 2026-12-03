```python
from itertools import combinations, permutations
from collections import Counter

def edge(u, v):
    return tuple(sorted((u, v)))

def seed(profile, role):
    a, *centers = profile
    p, q, r = role
    E = {edge(p,q), edge(p,0), edge(q,0), edge(r,a), edge(r,-a % 13), (6,7)}
    for d, c in zip(range(2,7), centers):
        h = (7*d) % 13
        for m in (c,-c):
            E.add(edge((m-h) % 13, (m+h) % 13))
    return frozenset(E)

def shift(F, t):
    def f(x):
        return (x+t) % 13 if x < 13 else x
    return frozenset(edge(f(x), f(y)) for x,y in F)

P, Q = (13,14,15), (13,15,14)
H = frozenset(combinations(range(13,16),2)) | frozenset(edge(x,(x+1)%13) for x in range(13))
profiles = []
for pr in permutations(range(1,7)):
    F = seed(pr,P)
    if len(F) == 16 and Counter(v for e in F for v in e) == {v:2 for v in range(16)}:
        assert len(F & H) == 2 and all(len(F & shift(F,t)) == 2 for t in range(1,13))
        profiles.append(pr)
print("Degree-correct profiles (a,c2,c3,c4,c5,c6):", profiles)
for i, p in enumerate(profiles):
    for j in range(i,len(profiles)):
        q = profiles[j]
        F, G = seed(p,P), seed(q,Q)
        counts = [len(F & shift(G,t)) for t in range(13)]
        t = next(t for t,x in enumerate(counts) if x>2)
        print((i+1,j+1), "shift", t, "common edges", sorted(F & shift(G,t)),
              "intersection histogram", sorted(Counter(counts).items()))
```
