```python
from collections import Counter
from itertools import combinations

n = 154
t = 77
seed = (0, 1, 4, 13, 28, 33, 47, 54, 64, 70, 72)
seed_set = set(seed)

def core_diffs(C):
    return {(x - y) % n for x in C for y in C if x != y}

def valid_core(C):
    H = core_diffs(C)
    return len(H) == 110 and H.isdisjoint({0, t})

assert valid_core(seed)
cores = [seed]
by_removed = Counter()
for old in seed:
    for new in range(n):
        if new in seed_set:
            continue
        C = tuple(sorted((seed_set - {old}) | {new}))
        if valid_core(C):
            cores.append(C)
            by_removed[old] += 1
assert len(cores) == len(set(cores))
print("one-mark replacements tried:", len(seed) * (n - len(seed)))
print("valid replacements by removed mark:", [(x, by_removed[x]) for x in seed])
print("valid cores including seed:", len(cores))

def search(C, r):
    # Odd/odd differences have exponents +/- (i-j). One bit tracks both.
    def distance(i, j):
        d = (i - j) % n
        return min(d, n - d)
    used = (1 << t) | 1
    for x, y in combinations(C, 2):
        used |= 1 << distance(x, y)
    assert used.bit_count() == 57

    rows = []
    for i in range(n):
        # (a^i b)(a^c)^-1 and its inverse, in normal form a^u b.
        forward = [(i - r*c) % n for c in C]
        both = forward + [(-r*u - t) % n for u in forward]
        if len(set(both)) == 22:
            rows.append((i, sum(1 << u for u in both)))

    counts = [0] * 8
    first = None
    def visit(chosen, options, even_used):
        nonlocal first
        k = len(chosen)
        counts[k] += 1
        if k == 7:
            if first is None:
                first = chosen
            return
        for pos, (i, mask) in enumerate(options):
            occupied = even_used
            for j in chosen:
                bit = 1 << distance(i, j)
                if occupied & bit:
                    break
                occupied |= bit
            else:
                remaining = [(j, m) for j, m in options[pos+1:] if not (m & mask)]
                visit(chosen + (i,), remaining, occupied)
    visit((), rows, used)
    return counts, first

def certificate(C, odd, r):
    D = [(c, 0) for c in C] + [(i, 1) for i in odd]
    def mul(x, y):
        i, e = x
        j, f = y
        return ((i + (r if e else 1)*j + t*e*f) % n, e ^ f)
    def inv(x):
        i, e = x
        return ((-r*i-t if e else -i) % n, e)
    H = Counter(mul(x, inv(y)) for x in D for y in D if x != y)
    assert all(H[i, e] == int(e == 1 or i not in (0, t))
               for e in (0, 1) for i in range(n))
    print("CERTIFIED D (i,e) means a^i b^e:", D)
    print("ordered-difference multiplicities:", dict(Counter(
        H[i, e] for e in (0, 1) for i in range(n))))

for r in (43, 111):
    assert r*r % n == 1 and r*t % n == t
    totals = [0] * 8
    maxima = Counter()
    certified = False
    for C in cores:
        counts, witness = search(C, r)
        if C == seed:
            print("r =", r, "seed counts by number of odd marks 0..7:", counts)
        totals = [a+b for a, b in zip(totals, counts)]
        maxima[max(k for k, v in enumerate(counts) if v)] += 1
        if witness is not None and not certified:
            certificate(C, witness, r)
            certified = True
    print("r =", r, "all (core, odd-set) counts at sizes 0..7:", totals)
    print("r =", r, "cores by maximum feasible odd-set size:", sorted(maxima.items()))
```
