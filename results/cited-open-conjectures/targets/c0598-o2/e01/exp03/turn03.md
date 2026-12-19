```python
from itertools import combinations
from math import comb

# Compute T3 independently for D={empty}, the mask for which I6 was
# counted in turn 2. A support has six distinct ordered vertices above it.
# For this D their permutations are automorphisms, but a pass must retain
# the exact vertex, not merely its support.
n = 24

def key(V):
    membership = {}
    for i, (support, tag) in enumerate(V):
        for a in support:
            membership[a] = membership.get(a, 0) | (1 << i)
    return tuple(sorted(membership.values())), tuple(V.index(v) for v in V)

def realize(K):
    membership, eq = K
    return tuple((tuple(a for a, m in enumerate(membership) if m & (1 << i)), t)
                 for i, t in enumerate(eq))

def additions(K, V):
    s = len(K[0])
    for j in range(4):
        for old in combinations(range(s), 3-j):
            support = old + tuple(range(s, s+j))
            tags = {t for S, t in V if S == support}
            weight = comb(n-s, j)
            for t in tags:
                yield (support, t), weight
            t = next(t for t in range(6) if t not in tags)
            yield (support, t), (6-len(tags))*weight

layers = [{((), ())}]
for _ in range(4):
    layer = set()
    for K in layers[-1]:
        V = realize(K)
        for w, _ in additions(K, V):
            layer.add(key(V+(w,)))
    layers.append(layer)
states = sorted(layers[4])
ids = {K:i for i,K in enumerate(states)}
print("ordered-token orbit counts, 0 to 4 tokens:", [len(L) for L in layers],
      flush=True)

moves = [[] for _ in range(4)]
safe, unequal_support = [], []
for h, K in enumerate(states):
    V = realize(K)
    R = set(V[3][0])
    safe.append(all(v != V[3] and R.intersection(v[0]) for v in V[:3]))
    unequal_support.append(all(v[0] != V[3][0] for v in V[:3]))
    dst = [{h} for _ in range(4)]  # exact-vertex pass
    for w, _ in additions(K, V):
        S = set(w[0])
        for i in range(4):
            if S.isdisjoint(V[i][0]):
                dst[i].add(ids[key(V[:i]+(w,)+V[i+1:])])
    for i in range(4):
        moves[i].append(tuple(dst[i]))

alive = safe[:]
sizes = [sum(alive)]
while True:
    good = [any(alive[t] for t in E) for E in moves[3]]
    # Three universal choices before the one existential robber response:
    # factoring the simultaneous cop move does not give the robber a turn.
    for i in (2,1,0):
        good = [all(good[t] for t in E) for E in moves[i]]
    nxt = [a and b for a,b in zip(alive, good)]
    sizes.append(sum(nxt))
    if nxt == alive:
        break
    alive = nxt
print("safe-state orbit counts through fixed point:", sizes)
print("fixed-point mismatches with 'safe and no cop has robber support':",
      sum(a != (b and c) for a,b,c in zip(alive, safe, unequal_support)))

starts = []
for K in layers[3]:
    C = realize(K)
    total = surviving = 0
    for w, weight in additions(K, C):
        total += weight
        if alive[ids[key(C+(w,))]]:
            surviving += weight
    assert total == n*(n-1)*(n-2)
    starts.append((surviving, K))
best = min(v for v,_ in starts)
print("T3(24) =", best)
print("minimizing initial cop types:",
      [realize(K) for v,K in starts if v==best])
print("range of surviving starts over initial cop types:",
      (best, max(v for v,_ in starts)))
```
