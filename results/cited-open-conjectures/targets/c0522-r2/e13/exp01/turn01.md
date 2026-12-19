```python
import itertools
from math import comb
import numpy as np

n = 23
L = 1 << n
F = L - 1
bits = [1 << i for i in range(n)]

def rot(a):
    return ((a << 1) & F) | (a >> 22)

def dist(a):
    a %= n
    return min(a, n - a)

cores = [
    h for h in itertools.combinations(range(1, 12), 4)
    if h == min(tuple(sorted(dist(t*d) for d in h)) for t in range(1, 12))
]
assert len(cores) == 30

pop = np.zeros(L, dtype=np.uint8)
for b in bits:
    pop[b:2*b] = pop[:b] + 1
U = np.flatnonzero(pop == 11).astype(np.int32)
r = U.copy()
for _ in range(22):
    r = rot(r)
    keep = U <= r
    U, r = U[keep], r[keep]
assert len(U) * 23 == comb(23, 11)
del r, keep
indices = [np.flatnonzero(U & b) for b in bits]
eligible = pop <= 9
nd = sum(comb(n, j) for j in range(10))
tot_good = tot_surv = pass_core = 0

def match_table(h):
    pm = np.zeros(L, dtype=np.bool_)
    pm[0] = True
    for i, b in enumerate(bits):
        # Pair the highest vertex i with a present lower neighbor j.
        for j in range(i):
            if dist(i-j) not in h:
                c = bits[j]
                dst = pm[b:2*b].reshape(-1, 2, c)
                src = pm[:b].reshape(-1, 2, c)
                dst[:, 1, :] |= src[:, 0, :]
    return pm

print("core distances are in H; U and D witnesses are bit masks", flush=True)
for h in cores:
    pm = match_table(h)
    q = pm[F ^ U]
    B = np.zeros(len(U), dtype=np.int32)
    for i, (b, ix) in enumerate(zip(bits, indices)):
        B[ix] |= pm[U[ix] ^ b].astype(np.int32) << i
    mismatch = q != (B != 0)
    if mismatch.any():
        j = int(np.flatnonzero(mismatch)[0])
        print(h, "universal rejected; orbit counts (q=1,B=0; q=0,B!=0)",
              int(np.count_nonzero(q & (B == 0))),
              int(np.count_nonzero(~q & (B != 0))),
              "first (U,q,B)", (int(U[j]), int(q[j]), int(B[j])), flush=True)
        continue

    pass_core += 1
    # Size 10 is needed: deleting wv tests D union {v} even when |D|=9.
    seeds = np.unique(B[q & (pop[B] <= 10)])
    if not len(seeds):
        tot_good += nd
        print(h, "universal passes; no B of size 1..10;",
              "extendable D", nd, "least removable w-edges", 14,
              "survivors", 0, flush=True)
        continue

    bad = np.zeros(L, dtype=np.bool_)
    for _ in range(23):
        bad[seeds] = True
        seeds = rot(seeds)
    seed_count = int(np.count_nonzero(bad))
    for b in bits:
        slabs = bad.reshape(-1, 2, b)
        slabs[:, 1, :] |= slabs[:, 0, :]
    good = eligible & ~bad
    forced = np.zeros(L, dtype=np.uint8)
    for b in bits:
        forced.reshape(-1, 2, b)[:, 0, :] += bad.reshape(-1, 2, b)[:, 1, :]
    removable = 23 - pop - forced
    least = int(np.min(removable, where=good, initial=24))
    best = int(np.argmax(good & (removable == least)))
    surv = np.flatnonzero(good & (removable == 0))
    ng = int(np.count_nonzero(good))
    tot_good += ng
    tot_surv += len(surv)
    print(h, "universal passes; unmatchable core 12-set orbits",
          int(np.count_nonzero(~q)), "distinct short B", seed_count,
          "extendable D", ng, "least removable w-edges", least,
          "example best D", best, "survivors", len(surv),
          "first survivor masks", surv[:5].tolist(), flush=True)
    del slabs, bad, good, forced, removable, surv

print("TOTAL: core representatives", len(cores), "D masks per core", nd,
      "universal passes", pass_core, "extendable (core,D)", tot_good,
      "all w-edges indispensable", tot_surv, flush=True)
```
