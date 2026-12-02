```python
from itertools import product, permutations
from collections import Counter
import numpy as np

I = np.arange(5)
words = [w for w in product(range(9), repeat=5)
         if all(w <= w[j:]+w[:j] for j in range(1, 5))]
W = np.array(words, dtype=np.int16)
M = np.zeros((len(W), 5, 5), dtype=np.int16)
M[:, I, I] = -1
M[:, (I+1)%5, I] = W//3 - 1
M[:, (I+2)%5, I] = W%3 - 1
det = np.zeros(len(W), dtype=np.int16)
for p in permutations(range(5)):
    if all((p[j]-j)%5 <= 2 for j in range(5)):
        inv = sum(p[i] > p[j] for i in range(5) for j in range(i+1, 5))
        det += (-1)**inv * M[:, p, I].prod(axis=1, dtype=np.int16)

V = np.array(list(product(range(3), repeat=5)), dtype=np.int16)
sv = V.sum(axis=1, dtype=np.int16)
Z = (0,)*6
starts = frozenset(tuple(j[i]+j[i-1] for i in range(5)) + (sum(j),)
                   for j in product(range(2), repeat=5))

def destinations(av, state):
    g = av + np.array(state[:5], dtype=np.int16)
    u = (-g)%3
    length = state[5] + sv + u.sum(axis=1, dtype=np.int16)
    ok = length%3 == 0
    return np.column_stack(((g[ok]+u[ok])//3, length[ok]//3))

def last_digit_accepts(av, state):
    u = (-av-np.array(state[:5], dtype=np.int16))%3
    return np.any(state[5]+sv+u.sum(axis=1, dtype=np.int16) == 15)

def weight(w):
    return 1 if len(set(w)) == 1 else 5

def code(w):
    return ''.join(map(str, w))

valid = np.flatnonzero(det%3)
print("digit encoding d_i=3(b_i+1)+(c_i+1); cyclic representatives, labeled matrices:",
      len(valid), sum(weight(words[i]) for i in valid), flush=True)

classes, labeled, leftovers = Counter(), Counter(), []
for i in valid:
    av = V @ M[i].T
    if last_digit_accepts(av, Z):
        n = 1
    elif any(last_digit_accepts(av, s)
             for s in set(map(tuple, destinations(av, Z).tolist()))):
        n = 2
    else:
        leftovers.append(i)
        continue
    # The unmarked initial state has a zero-digit self-loop, so this
    # witness works for every greater exponent by prefixing low zero digits.
    classes[n] += 1
    labeled[n] += weight(words[i])

print("first unmarked acceptance at n=1,2 (classes; labeled):",
      dict(classes), dict(labeled))
print("remaining classes:", len(leftovers), "first codes:",
      [code(words[i]) for i in leftovers[:40]], flush=True)

profiles = Counter()
for i in leftovers:
    av = V @ M[i].T
    layer = starts
    seen, profile, cache = {}, [], {}
    while layer not in seen:
        seen[layer] = len(profile)
        profile.append((len(layer), sum(s[5] == 5 for s in layer)))
        nxt = set()
        for s in layer:
            if s not in cache:
                cache[s] = frozenset(map(tuple, destinations(av, s).tolist()))
            nxt.update(cache[s])
        layer = frozenset(nxt)
    mu = seen[layer]
    period = len(profile)-mu
    bad = []
    for j, (_, accepting) in enumerate(profile):
        if accepting == 0:
            if j >= 2:
                bad.append(j)
            elif j >= mu:
                bad.append(j + ((2-j+period-1)//period)*period)
    profiles[(mu, period, bool(bad))] += 1
    if len(leftovers) <= 25 or bad:
        print("A", code(words[i]), "det", int(det[i]), "(states, accepting)", profile,
              "repeat at", len(profile), "of", mu, "first bad n", min(bad, default=None),
              flush=True)
    if bad:
        break
print("marked orbit profiles (preperiod, period, has bad n>=2):", dict(profiles))
```
