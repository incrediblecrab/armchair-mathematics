```python
from collections import Counter, defaultdict
from functools import cache
from itertools import product

# Six-bit multiplicities encode a sorted multiset of block sizes, without carries.
U = [0] + [1 << (6*(s-1)) for s in range(1, 38)]
ONE = {(1, 0): 1}
SEED = ((3, 3, 12), (7, 3, 6))

def edge_choices(states, lo):
    out = defaultdict(int)
    for (a, q), count in states.items():
        out[a, q] += count                 # keep the edge to the parent
        if a >= lo:
            out[0, q + U[a]] += count      # cut it and close the open component
    return out

def join(parent, child, lo):
    out = defaultdict(int)
    choices = edge_choices(child, lo)
    for (a, q), x in parent.items():
        for (b, r), y in choices.items():
            out[a+b, q+r] += x*y
    return out

@cache
def path(s, lo):
    return ONE if s == 1 else join(ONE, path(s-1, lo), lo)

@cache
def leg_choices(triple, lo):
    d, b, c = triple
    fork = join(join(ONE, path(b, lo), lo), path(c, lo), lo)
    for _ in range(d-1):
        fork = join(ONE, fork, lo)
    return edge_choices(fork, lo)

def type_counts(pair, lo):
    # With no singleton allowed, both hub leaves must be kept.
    hub = [(3, 0, 1)] if lo == 2 else [(3, 0, 1), (2, U[1], 2), (1, 2*U[1], 1)]
    out = defaultdict(int)
    left, right = (leg_choices(t, lo) for t in pair)
    for h, closed, ways in hub:
        for (a, q), x in left.items():
            for (b, r), y in right.items():
                out[closed + q + r + U[h+a+b]] += ways*x*y
    return out

def partitions(n, lo):
    if n == 0:
        yield ()
    for s in range(lo, n+1):
        for rest in partitions(n-s, s):
            yield (s,) + rest

def code(parts):
    return sum(U[s] for s in parts)

def theorem_weight(parts, n):
    odd = [s for s in parts if s % 2]
    if len(odd) != 1 or odd[0] < 3:
        return 0
    j, k = len(parts)-1, (n-3)//2
    return (-1 if (k-j) % 2 else 1) * (1 << j) * odd[0]

def triples(M):
    return [(d, b, M-d-b) for d in range(3, M, 2)
            for b in range(3, M-d-1, 2)]

def small_sides(pair):
    sides = {1}
    for d, b, c in pair:
        sides.update(range(1, max(b, c)+1))
        sides.update(range(b+c+1, d+b+c+1))
    return sides

def full_check(pair, n, parts, weights):
    full = type_counts(pair, 1)
    assert sum(full.values()) == 1 << (n-1)
    total = sum(1 for _ in partitions(n, 1))
    by_odd = Counter()
    for q, w in weights.items():
        if w and q in full:
            by_odd[next(s for s in parts[q] if s % 2)] += w*full[q]
    print("full check:", pair, "types", len(full), "/", total,
          "cut sets", sum(full.values()), "coefficient", sum(by_odd.values()),
          "signed subtotals by odd block size", sorted(by_odd.items()), flush=True)
    return len(full) == total

for m in (3, 2):
    n = 12*m + 1
    parts = {code(p): p for p in partitions(n, 2)}
    weights = {q: theorem_weight(p, n) for q, p in parts.items()}
    pairs = list(product(triples(6*m), triples(6*m-2)))
    if m == 3:
        pairs.remove(SEED)
        pairs.insert(0, SEED)
    screen = Counter()
    failures, hits, coeffs = {}, [], Counter()
    for pair in pairs:
        missing_sides = set(range(1, n//2+1)) - small_sides(pair)
        if missing_sides:
            screen[min(missing_sides)] += 1
            continue
        counts = type_counts(pair, 2)
        assert counts.keys() <= parts.keys()
        missing = parts.keys() - counts.keys()
        coeff = sum(weights[q]*v for q, v in counts.items())
        coeffs[coeff] += 1
        if pair == SEED:
            print("seed:", "singleton-free types", len(counts), "/", len(parts),
                  "b_(5,4^8)", counts.get(code((5,)+(4,)*8), 0),
                  "coefficient", coeff, flush=True)
            full_check(pair, n, parts, weights)
        if missing:
            failures[pair] = (missing, coeff)
        else:
            hits.append((pair, coeff))
    print("m", m, "tested", len(pairs), "two-block survivors", sum(coeffs.values()),
          "first missing small side histogram", sorted(screen.items()),
          "survivor coefficient histogram", sorted(coeffs.items()), flush=True)
    print("CPET pairs and coefficients:", hits, flush=True)
    if hits:
        pair, coeff = max(hits, key=lambda x: x[1])
        assert full_check(pair, n, parts, weights)
    if failures:
        best = sorted(failures, key=lambda p: (len(failures[p][0]), p))[:3]
        for pair in best:
            missing, coeff = failures[pair]
            witness = min((parts[q] for q in missing), key=lambda p: (len(p), p))
            print("near miss:", pair, "missing singleton-free types", len(missing),
                  "one missing type", witness, "coefficient", coeff)
        remaining = set(failures)
        cover = []
        while remaining:
            freq = Counter(q for pair in remaining for q in failures[pair][0])
            q = min(freq, key=lambda t: (-freq[t], len(parts[t]), parts[t]))
            cover.append((parts[q], freq[q]))
            remaining = {pair for pair in remaining if q not in failures[pair][0]}
        print("missing-type cover of two-block survivors that fail (type, newly excluded):",
              cover, flush=True)
```
