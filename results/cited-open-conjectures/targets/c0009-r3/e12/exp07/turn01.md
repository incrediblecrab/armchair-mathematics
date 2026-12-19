```python
from itertools import combinations, permutations
from collections import Counter
import math
import random
import numpy as np

names = "L0 L1 L2 L3 R0 R1 R2 R3 X1 X2 X3".split()
w = np.array([9, 9, 9, 1, 9, 9, 9, 1, 9, 9, 1])
big = tuple(i for i in range(11) if w[i] == 9)
small = (3, 7, 10)
blue = np.zeros((11, 11), dtype=bool)

def join(i, j):
    blue[i, j] = blue[j, i] = True

for i in range(4):
    for j in range(4):
        if i != j or i == 0:
            join(i, 4+j)
for i in (1, 2, 3):
    join(7+i, i)
    join(7+i, 4+i)
join(8, 9)
join(9, 10)
red = ~blue

def ranks(words):
    x = np.asarray(words, dtype=np.uint8)
    m, n = x.shape
    lo = np.ones((m, n), dtype=np.uint8)
    hi = lo.copy()
    # Increasing endpoint gap. Before updating (i,j), hi[j] and lo[i]
    # only use strictly shorter gaps. Either endpoint may start the path.
    for d in range(1, n):
        q = red[x[:, :-d], x[:, d:]]
        a = np.where(q, hi[:, d:] + 1, 1)
        b = np.where(q, lo[:, :-d] + 1, 1)
        np.maximum(lo[:, :-d], a, out=lo[:, :-d])
        np.maximum(hi[:, d:], b, out=hi[:, d:])
    return np.stack((lo.max(axis=1), hi.max(axis=1)), axis=1)

rng = random.Random(470031)
def direct(x):
    best = [1, 1]
    for k in range(2, len(x)+1):
        for s in combinations(range(len(x)), k):
            for h in (0, 1):
                p = [s[~(z//2)] if (z+h)%2 else s[z//2] for z in range(k)]
                if all(red[x[i], x[j]] for i,j in zip(p,p[1:])):
                    best[h] = k
    return best

tiny = [[rng.randrange(11) for _ in range(10)] for _ in range(32)]
assert ranks(tiny).tolist() == [direct(x) for x in tiny]
base = np.repeat(np.arange(11), w)
B = blue[np.ix_(base, base)]
print("n, blue edges, blue triangles, required edges:",
      len(base), int(B.sum())//2,
      sum(bool(B[i,j] and B[i,k] and B[j,k])
          for i,j,k in combinations(range(len(base)),3)),
      math.comb(75-31+2,2))
ind = max(sum(int(w[i]) for i in s)
          for k in range(1,12) for s in combinations(range(11),k)
          if all(red[i,j] for i,j in combinations(s,2)))
print("maximum red clique:", ind, "blue degrees by class:", (blue @ w).tolist())

# First exhaust the order of the eight large contiguous classes. Deleting
# the singletons preserves every witness, regardless of their positions.
orders = list(permutations(big))
core_hist = Counter()
core_score = []
for k in range(0,len(orders),192):
    u = orders[k:k+192]
    r = ranks(np.repeat(np.asarray(u, dtype=np.uint8),9,axis=1))
    v = r.max(axis=1).tolist()
    core_hist.update(v)
    core_score.extend(v)
print("one-run 72-vertex core: max rank -> number of orders", sorted(core_hist.items()))
print("full one-run orders excluded by core alone:",
      sum(v>30 for v in core_score)*11*10*9, "of", math.factorial(11), flush=True)

def expand(order):
    return [c for c in order for _ in range(int(w[c]))]

def compressed(x):
    from itertools import groupby
    return " ".join(f"{names[c]}:{len(list(g))}" for c,g in groupby(x))

def eval_pool(pool, desc):
    hist = Counter()
    best = None
    for k in range(0,len(pool),192):
        u = pool[k:k+192]
        for x,(a,b) in zip(u,ranks(u).tolist()):
            hist[max(a,b)] += 1
            q = (max(a,b),a+b,a,b)
            if best is None or q < best[0]:
                best = (q,x)
    print(desc, "histogram",sorted(hist.items()), "best orientations",best[0][2:],
          "word",compressed(best[1]), flush=True)
    return best

m = min(core_score)
shortlist = [u for u,v in zip(orders,core_score) if v==m]
pool = []
for _ in range(3072):
    u = list(rng.choice(shortlist))
    for c in small:
        u.insert(rng.randrange(len(u)+1),c)
    pool.append(expand(u))
eval_pool(pool,"full one-run, minimum-core seeds")

pool = []
for k in range(2,6):
    for _ in range(1024):
        runs = [(c,1) for c in small]
        for c in big:
            cuts = [0]+sorted(rng.sample(range(1,9),k-1))+[9]
            runs.extend((c,b-a) for a,b in zip(cuts,cuts[1:]))
        rng.shuffle(runs)
        pool.append([c for c,s in runs for _ in range(s)])
eval_pool(pool,"full split orders, 1024 each at 2,3,4,5 pieces per large class")
```
