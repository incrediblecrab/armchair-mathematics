```python
from collections import Counter, defaultdict
from itertools import combinations, combinations_with_replacement, permutations, product
from operator import itemgetter

# A bit at index sum(x_i * 5**i) represents x in C_5^4.
G = list(range(625))
digits = [tuple(x // 5**i % 5 for i in range(4)) for x in G]
FULL = (1 << 625) - 1
steps = []
for i in range(4):
    d = 5**i
    wrap = sum(1 << x for x in G if digits[x][i] == 4)
    steps.append((d, 4*d, FULL ^ wrap, wrap))
moves = [[steps[i] for i in range(4) if v >> i & 1] for v in range(16)]

def layers(B):
    dp = [1] + [0]*12
    n = 0
    for v, m in enumerate(B):
        for _ in range(m):
            n += 1
            for k in range(min(n, 12), 0, -1):
                if dp[k] == FULL:
                    continue
                a = dp[k-1]
                for d, e, lo, hi in moves[v]:
                    a = ((a & lo) << d) | ((a & hi) >> e)
                dp[k] |= a
    return dp

# Exact branch cut: if ker(a) is contained in Sigma_10(B), a projected
# five-term zero sum in T suffices. Enumerate projected T in sorted order.
proj = [()]
proj_counts = [1]
for n in range(1, 10):
    nxt = []
    for t in proj:
        for x in range(t[-1] if t else 0, 5):
            if not any((sum(c) + x) % 5 == 0 for c in combinations(t, 4)):
                nxt.append(t + (x,))
    proj = nxt
    proj_counts.append(len(proj))
assert not proj
print("projected prefixes avoiding a five-term zero sum:", proj_counts, flush=True)

kernels = []
for a in digits[1:]:
    if next(u for u in a if u) == 1:
        kernels.append(sum(1 << x for x in G
                           if sum(u*v for u, v in zip(a, digits[x])) % 5 == 0))
assert len(kernels) == 156 and all(h.bit_count() == 125 for h in kernels)

# Reflect each coordinate to have at most 12 ones, then sort the four
# coordinate totals. Since |B|=25, no reflection tie is possible.
halves = defaultdict(lambda: defaultdict(list))
for m in product(range(5), repeat=8):
    n = sum(m)
    if n in (0, 5, 10, 15, 20, 25):
        a,b,c,d,e,f,g,h = m
        key = (b+d+f+h, c+d+g+h, e+f+g+h)
        halves[n][key].append(bytes(m))

classes = labelled = 0
cuts = Counter()
res_profiles = Counter()
res_examples = []
sizes = Counter()
for w in combinations_with_replacement((0, 5, 10), 4):
    maps = []
    for p in permutations(range(4)):
        if all(w[i] == w[p[i]] for i in range(4)):
            perm = [sum(((v >> i) & 1) << p[i] for i in range(4)) for v in range(16)]
            maps.append(itemgetter(*perm))
    seen = set()
    raw = 0
    for key, lower in halves[25-w[3]].items():
        upper = halves[w[3]].get(tuple(w[i]-key[i] for i in range(3)), ())
        raw += len(lower)*len(upper)
        for l in lower:
            for u in upper:
                B = l+u
                if B in seen:
                    continue
                seen.update(bytes(f(B)) for f in maps)
                classes += 1
                dp = layers(B)
                assert not (dp[5] & 1)
                sizes[dp[10].bit_count()] += 1
                # A full layer suffices for *every* extension: take any j terms.
                j = next((j for j in range(1, 8) if dp[5+j] == FULL), None)
                if j is not None:
                    cuts["full layer, j="+str(j)] += 1
                    continue
                holes = FULL ^ dp[10]
                if any(not (h & holes) for h in kernels):
                    cuts["five projected terms"] += 1
                    continue
                cuts["unresolved"] += 1
                res_profiles[w] += 1
                if len(res_examples) < 12:
                    res_examples.append((list(B), [dp[i].bit_count() for i in range(6,13)]))
    assert raw == len(seen)
    labelled += raw * (384 // len(maps))

print("labelled zero-sum blocks:", labelled, "cube-symmetry classes:", classes)
print("class counts by exact extension cut:", sorted(cuts.items()))
print("min/max |Sigma_10(B)|:", min(sizes), max(sizes))
print("unresolved by oriented coordinate totals:", sorted(res_profiles.items()))
print("unresolved examples (multiplicities in bit-index order; layer sizes 6..12):", res_examples)
```
