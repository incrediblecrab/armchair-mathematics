```python
from itertools import combinations, permutations
from collections import Counter, defaultdict
from functools import reduce
from operator import xor

r = 4
V = tuple(range(1 << r))
maps = []
for pi in permutations(range(r)):
    f = [sum(((v >> i) & 1) << pi[i] for i in range(r)) for v in V]
    for b in V:
        maps.append(tuple(x ^ b for x in f))

class Digits:
    def __init__(self, H, p):
        self.p = p
        B = p
        while B <= 2*r*p:
            B *= p
        self.B = B
        self.place = [B**i for i in range(r+1)]
        self.a = [1 + sum(self.place[i+1] for i in range(r) if v >> i & 1)
                  for v in V]
        sums = {0}
        for v in H:
            sums = {s + d*self.a[v] for s in sums for d in range(p)}
        self.bucket = defaultdict(list)
        for s in sums:
            self.bucket[tuple((s//b) % p for b in self.place)].append(s)
        self.cache = {}

    def step(self, R):
        out = set()
        for c in R:
            if c not in self.cache:
                key = tuple((-(c//b)) % self.p for b in self.place)
                self.cache[c] = tuple((c+s)//self.p for s in self.bucket[key])
            out.update(self.cache[c])
        return frozenset(out)

    def accepts(self, R):
        return any(c % self.B == r for c in R)

for p in (2, 3):
    domain = {h for h in combinations(V, 2*r)
              if (reduce(xor, h) != 0 if p == 2
                  else all((v ^ 15) not in h for v in h))}
    total_H = len(domain)
    heavy_first = Counter()
    light_tests = Counter()
    light_fail = Counter()
    cycles = Counter()
    samples = []
    orbits = 0
    n0 = 1
    while p == 2 and p**n0 <= 2*r:
        n0 += 1
    while domain:
        H = min(domain)
        orb = {tuple(sorted(f[v] for v in H)) for f in maps}
        assert orb <= domain
        domain -= orb
        w = len(orb)
        orbits += 1
        D = Digits(H, p)
        R = frozenset({0})
        n = 0
        while True:
            T = D.step(R)
            n += 1
            if D.accepts(T):
                first = n
                break
            if T == R:
                first = None
                break
            assert R <= T
            R = T
        heavy_first[first] += w
        if first is not None and first <= n0:
            continue
        outside = sorted(set(V) - set(H))
        lights = ((v,)*r for v in outside) if p == 2 else combinations(outside, r)
        for L in lights:
            R = {0}
            for v in L:
                R |= {c+D.a[v] for c in R}
            R = frozenset(R)
            seen = {}
            n = 0
            sizes = [len(R)]
            while first is None or n+1 < first:
                R = D.step(R)
                n += 1
                sizes.append(len(R))
                if n < n0:
                    continue
                if R in seen:
                    cycles[(seen[R], n-seen[R])] += w
                    break
                seen[R] = n
                light_tests[n] += w
                if not D.accepts(R):
                    light_fail[n] += w
                    if len(samples) < 3:
                        samples.append((H, L, p**n, tuple(sizes),
                                        sorted(Counter(c % D.B for c in R).items())))
    print("p,rank,heavy supports,orbits:", p,r,total_H,orbits)
    print("first heavy-only accepting exponent n (None = never):", dict(heavy_first))
    print("full light configurations needing test by n:", dict(light_tests))
    print("failed full configurations by n:", dict(light_fail),
          "repeated sets (start,period):", dict(cycles))
    print("first failures (H,L,q,layer sizes,terminal length-carry histogram):", samples)
```

