```python
from collections import Counter, defaultdict
from functools import cache
from itertools import combinations

def transpose(p):
    return tuple(sum(x >= j for x in p) for j in range(1, max(p, default=0) + 1))

def stretch(p, m):
    return tuple(m * x for x in p)

def second_row_twos(lam, mu, nu):
    a, b = lam
    c, d = mu
    e, f, g = nu
    r, s = e - a, f - b
    if r < 0 or s < 0 or r + s + g != c + d:
        return ()
    # Row 1 is all ones. If row 2 has x twos, row 3 has d-x.
    return tuple(x for x in range(s + 1)
                 if 0 <= d - x <= g
                 and f - x <= a and g - (d - x) <= b and g <= f - x
                 and x <= r and d <= r + s - x)

@cache
def columns(k, h):
    return tuple((col, tuple(int(i in col) for i in range(k)))
                 for col in combinations(range(k), h))

@cache
def compatible(k, top, bottom, right_top, right):
    overlap = range(max(top, right_top), min(bottom, right_top + len(right)))
    return tuple((col, inc) for col, inc in columns(k, bottom - top)
                 if all(col[i - top] <= right[i - right_top] for i in overlap))

def lr(lam, mu, nu):
    # LR column reading: right to left, top to bottom within each column.
    # Since a column is strictly increasing, adding it to a lattice prefix
    # preserves the lattice condition iff the new endpoint is a partition.
    outer = transpose(nu)
    inner = transpose(lam) + (0,) * (len(outer) - lam[0])
    k = len(mu)
    states = {((), (0,) * k): 1}
    right_top = 0
    for j in reversed(range(len(outer))):
        top, bottom = inner[j], outer[j]
        nxt = defaultdict(int)
        for (right, used), multiplicity in states.items():
            for col, inc in compatible(k, top, bottom, right_top, right):
                v = tuple(a + b for a, b in zip(used, inc))
                # Exactly j columns remain; each can use a letter at most once.
                if (all(0 <= target - n <= j for n, target in zip(v, mu))
                        and all(a >= b for a, b in zip(v, v[1:]))):
                    nxt[col, v] += multiplicity
        states, right_top = nxt, top
    return sum(states.values())

named = ((5, 2), (7, 4), (9, 6, 3))
def counts(seed):
    t = tuple(map(transpose, seed))
    return tuple(lr(*(stretch(p, m) for p in t)) for m in (1, 2, 3, 4))

print("named:", named, "row-2 twos:", second_row_twos(*named),
      "transposed:", tuple(map(transpose, named)), "counts:", counts(named), flush=True)

inputs = [(a, b) for a in range(1, 8) for b in range(1, a + 1)]
seeds = []
tested = 0
for lam in inputs:
    for mu in inputs:
        size = sum(lam) + sum(mu)
        for e in range(1, 11):
            for f in range(1, e + 1):
                g = size - e - f
                # Edge overlap of consecutive skew rows in nu/lam.
                if not (1 <= g <= f and f > lam[0] and g > lam[1]):
                    continue
                nu = (e, f, g)
                tested += 1
                if len(second_row_twos(lam, mu, nu)) == 3:
                    seeds.append((lam, mu, nu))

seeds.sort(key=lambda t: (sum(t[2]), t))
assert named in seeds
print("connected ordered triples:", tested, "base-3 seeds:", len(seeds), flush=True)
hist = Counter()
examples = {}
for seed in seeds:
    v = counts(seed)
    assert v[0] == 3, (seed, v)
    hist[v] += 1
    examples.setdefault(v, seed)
    if v not in ((3, 5, 7, 9), (3, 6, 10, 15)):
        print("off-branch:", seed, "transposed:", tuple(map(transpose, seed)), v, flush=True)
for v in sorted(hist):
    print("counts:", v, "frequency:", hist[v], "smallest seed:", examples[v])
```
