```python
from random import Random
from collections import Counter

rng = Random(731219)
stats, found = Counter(), set()

def rotate(i, s):
    return 3*(i//3) + (i+s)%3

def sample(k):
    V = range(3*k)
    F = [set() for _ in V]
    for v in range(0,3*k,3):
        F[v].add(v+1) if v == 0 or rng.randrange(3) == 1 else None
        if not F[v] and rng.randrange(2):
            F[v].add(v+2)
        for t in range(v+3,3*k,3):
            for j in range(t,t+3):
                d = rng.randrange(3)
                if d == 1:
                    F[v].add(j)
                if d == 2:
                    F[t].add(rotate(v, -(j%3)))
    for v in range(0,3*k,3):
        for s in (1,2):
            F[v+s] = {rotate(i,s) for i in F[v]}
    return F

for k in range(2,6):
    for trial in range(70000):
        F = sample(k)
        V = range(3*k)
        def wit(i,j):
            return {t for t in F[i] if j in F[t]}
        def priv(i,u):
            return {j for j in F[u]-F[i]-{i} if wit(i,j) == {u}}
        if len(F[0]) - len(set().union(*(F[t] for t in F[0])) - F[0] - {0}) != 1:
            continue
        if priv(0,1) or len(wit(0,1)) != 1:
            continue
        w, = wit(0,1)
        K = priv(w,1)
        if not K:
            continue
        H = {0,w}
        J = {i for i in V if i != 1 and 1 not in F[i] and set() < wit(i,1) <= H}
        joint = {j for j in J if wit(j,1) == H}
        key = (bool(J), bool(joint))
        stats[k,key] += 1
        if key not in found:
            found.add(key)
            print("n",3*k,"key",key,"orbit rows",{v:sorted(F[v]) for v in V if v%3==0},
                  "dirty witness",w,"private",sorted(K),"outside losers",sorted(J),
                  "joint-only",sorted(joint),"dirty coefficient",1+bool(wit(w,1)-H))
    if len(found)==3:
        break
print("counts:",sorted(stats.items()))
```
