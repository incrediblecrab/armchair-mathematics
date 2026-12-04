```python
from collections import Counter, defaultdict
from functools import cache
from itertools import combinations
from math import comb

@cache
def canon(s):
    if len(s) == 1:
        return s
    h = len(s) // 2
    return "".join(sorted((canon(s[:h]), canon(s[h:])), reverse=True))

sites = range(16)
orbits = Counter(canon(f"{m:016b}") for m in range(1 << 16) if m.bit_count() == 8)
reps = sorted(orbits)
assert sum(orbits.values()) == comb(16, 8) == 12870

def restricted(m, subset):
    s = ["."] * 16
    for i in subset:
        s[i] = m[i]
    return canon("".join(s))

def profile(m, k):
    return tuple(sorted(Counter(restricted(m, t) for t in combinations(sites, k)).items()))

groups = defaultdict(list)
for m in reps:
    groups[profile(m, 3)].append(m)
pairs = sorted(pair for g in groups.values() for pair in combinations(g, 2))
for a, b in pairs:
    assert all(profile(a, k) == profile(b, k) for k in (1, 2))

A, B = "1100", "1010"
seeds = (A+A+B+B, A+B+A+B)
assert all(canon(m) == m for m in seeds)
assert tuple(sorted(seeds)) in pairs
four_key = canon("11..11.." + "." * 8)
control = tuple(sum(restricted(m, t) == four_key for t in combinations(sites, 4))
                for m in seeds)
assert control == (1, 0)
print("labeled masks, orbits, triple profiles, tied pairs:",
      sum(orbits.values()), len(reps), len(groups), len(pairs))
print("profile group size -> multiplicity:", sorted(Counter(map(len, groups.values())).items()))
print("seed four-site control:", control)
for i, (a, b) in enumerate(pairs, 1):
    print("triple-tied pair", i, a, b)

@cache
def tree(m, length):
    if len(m) == 1:
        leaf = ()
        u = (leaf, leaf, leaf) if m == "0" else ((leaf, leaf),)
        for _ in range(length - 1):
            u = (u,)
        return u
    h = len(m) // 2
    return tuple(sorted((tree(m[:h], length), tree(m[h:], length))))

@cache
def size(t):
    return 1 + sum(map(size, t))

def evaluator(q, p, n):
    den = [(1 - pow(q, k, p)) % p for k in range(1, n + 1)]
    inv = [0] + [pow(x, -1, p) for x in den]
    D = 1
    for x in den:
        D = D * x % p

    @cache
    def rooted(t):
        f = [0, 1]
        for child in t:
            s, g = rooted(child)
            h = [0] * (len(f) + len(g) - 1)
            for i, x in enumerate(f):
                h[i] += x * s
                for j in range(1, len(g)):
                    h[i+j] -= x * g[j]
            f = [x % p for x in h]
        assert len(f) == size(t) + 1 and f[0] == 0
        return sum(x * inv[k] for k, x in enumerate(f)) % p, tuple(f)

    assert rooted(((),))[0] == (inv[1]**2 - inv[2]) % p
    return lambda t: rooted(t)[0], D

for length in (1, 2, 3):
    n = 79 + 16 * (length - 1)
    trees = {m: tree(m, length) for m in reps}
    assert len(set(trees.values())) == len(reps)
    assert all(size(t) == n and all(size(c) == (n-1)//2 for c in t)
               for t in trees.values())  # The root is the unique centroid.
    results = []
    for q, p in ((3, 998244353), (7, 167772161)):
        S, D = evaluator(q, p, n)
        vals = {m: S(t) for m, t in trees.items()}
        results.append(vals)
        deltas = [(vals[a] - vals[b]) % p for a, b in pairs]
        prod2 = 1
        for d in deltas:
            prod2 = prod2 * d * d % p
        print("length, n, q, p, D_n:", length, n, q, p, D)
        print("  seed S in given order:", tuple(vals[m] for m in seeds))
        print("  differences by pair ID:", deltas, "product of squares:", prod2)
        print("  distinct S among all mask orbits:", len(set(vals.values())))
    survivors = [(a, b) for a, b in combinations(reps, 2)
                 if all(v[a] == v[b] for v in results)]
    print("  both-point survivors among all mask orbits:", survivors)
```
