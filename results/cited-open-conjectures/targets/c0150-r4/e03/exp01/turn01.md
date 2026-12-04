```python
from array import array
from collections import Counter, defaultdict
from functools import cache
from itertools import combinations
from operator import mul
import numpy as np

p = 998244353
N = 20

def partitions(total, hi, lo=1):
    if total == 0:
        yield ()
    for k in range(lo, min(total, hi) + 1):
        for rest in partitions(total - k, hi, k):
            yield (k,) + rest

# A rooted word is 1, followed by its sorted child words, followed by 0.
# Rooted IDs are ordered by (vertex count, word).
groups = [range(0)]
kids, words = [], []

def forests(part):
    if not part:
        yield ()
        return
    group = groups[part[-1]]
    for prefix in forests(part[:-1]):
        for i in range(max(group.start, prefix[-1] if prefix else 0), group.stop):
            yield prefix + (i,)

def open_word(branches):
    w = 1
    for i in branches:
        w = (w << words[i].bit_length()) | words[i]
    return w

for n in range(1, 11):
    new = sorted((open_word(b) << 1, b)
                 for part in partitions(n - 1, n - 1) for b in forests(part))
    start = len(kids)
    for w, b in new:
        words.append(w)
        kids.append(b)
    groups.append(range(start, len(kids)))

word_id = {w: i for i, w in enumerate(words)}
assert len(word_id) == len(words)
print("rooted counts, orders 1..10:", [len(g) for g in groups[1:]], flush=True)

def tables(q):
    inv = [0] + [pow((1 - pow(q, k, p)) % p, -1, p) for k in range(1, N + 1)]
    F, factors, join_weights = [], [], []

    def root(branches):
        f = [1]  # coefficients starting at z^1
        for i in branches:
            h = factors[i]  # P_i - F_i(z), starting at z^0
            out = [0] * (len(f) + len(h) - 1)
            for a, x in enumerate(f):
                for b, y in enumerate(h):
                    out[a+b] += x*y
            f = [v % p for v in out]
        return f

    def L(f):
        return sum(map(mul, f, inv[1:])) % p

    for branches in kids:
        f = root(branches)
        h = [L(f)] + [(-x) % p for x in f]
        F.append(f)
        factors.append(h)
        # Entry k-1 is L(z^k (P_i - F_i(z))).
        join_weights.append([sum(map(mul, h, inv[k:])) % p
                             for k in range(1, N - len(f) + 1)])
    return root, L, F, join_weights

root3, L3, F3, J3 = tables(3)
codes, residues = array('Q'), array('I')

for part in partitions(19, 9):
    s = part[-1]
    group = groups[s]
    for prefix in forests(part[:-1]):
        f = root3(prefix)
        w = open_word(prefix) << (2*s)
        for i in range(max(group.start, prefix[-1] if prefix else 0), group.stop):
            residues.append(sum(map(mul, f, J3[i])) % p)
            codes.append((w | words[i]) << 1)

one = len(codes)
for a in groups[10]:
    for b in range(a, groups[10].stop):
        residues.append(sum(map(mul, F3[a], J3[b])) % p)
        codes.append((words[a] << 20) | words[b])

two = len(codes) - one
print("unique centroid, two centroids, total:", one, two, len(codes), flush=True)
assert (one, two) == (564225, 258840)
assert codes.itemsize == 8 and residues.itemsize == 4
assert len(np.unique(np.frombuffer(codes, dtype=np.uint64))) == len(codes)

values = np.frombuffer(residues, dtype=np.uint32)
order = np.argsort(values)
v = values[order]
ties = defaultdict(set)
for j in np.flatnonzero(v[:-1] == v[1:]):
    ties[int(v[j])].update((codes[int(order[j])], codes[int(order[j+1])]))

def pair_count(buckets):
    return sum(len(b)*(len(b)-1)//2 for b in buckets)

print("q=3 distinct residues:", len(codes) - sum(len(b)-1 for b in ties.values()))
print("q=3 nonsingleton bucket histogram (size: count):",
      dict(sorted(Counter(map(len, ties.values())).items())))
print("q=3 tied unordered pairs:", pair_count(ties.values()), flush=True)

def split_words(bits):
    start = depth = 0
    for j, ch in enumerate(bits):
        depth += 1 if ch == '1' else -1
        assert depth >= 0
        if depth == 0:
            yield int(bits[start:j+1], 2)
            start = j + 1
    assert start == len(bits)

def branches_of(code):
    bits = format(code, 'b')
    assert len(bits) == 40
    top = tuple(split_words(bits))
    if len(top) == 1:
        return tuple(word_id[w] for w in split_words(bits[1:-1]))
    a, b = (word_id[w] for w in top)
    return kids[a] + (b,)

root9, L9, _, _ = tables(9)
survivors = []
product = 1
for r, bucket in sorted(ties.items()):
    evaluations = []
    for c in sorted(bucket):
        branches = branches_of(c)
        assert L3(root3(branches)) == r
        evaluations.append((c, L9(root9(branches))))
    for (a, x), (b, y) in combinations(evaluations, 2):
        product = product * (x-y)**2 % p
        if x == y:
            survivors.append((a, b))
print("pairs still tied after q=9:", len(survivors))
print("product of squared q=9 differences over q=3 tied pairs, mod p:", product,
      flush=True)

# Exact fallback: count edge subsets by component sizes, keeping the root
# component separate until its parent edge has been processed.
@cache
def cut_counts(branches):
    counts = {(1, ()): 1}
    for child in branches:
        nxt = Counter()
        for (u, U), m in counts.items():
            for (v, V), n in cut_counts(kids[child]).items():
                rest = tuple(sorted(U + V))
                nxt[u+v, rest] += m*n
                nxt[u, tuple(sorted(rest + (v,)))] += m*n
        counts = nxt
    return counts

@cache
def cleared_term(part):
    a = [1]
    for k in range(1, N+1):
        a = [x-y for x, y in zip(a + [0]*k, [0]*k + a)]
    for k in part:
        for i in range(k, len(a)):
            a[i] += a[i-k]
        assert not any(a[-k:])
        del a[-k:]
    assert len(a) == 191
    return a

@cache
def cleared(code):
    counts = Counter()
    for (u, U), m in cut_counts(branches_of(code)).items():
        counts[tuple(sorted(U + (u,)))] += m
    assert sum(counts.values()) == 2**19
    coeff = [0]*191
    for part, m in counts.items():
        sign = (-1)**(N-len(part))
        for i, x in enumerate(cleared_term(part)):
            coeff[i] += sign*m*x
    return coeff

for a, b in survivors:
    diff = [x-y for x, y in zip(cleared(a), cleared(b))]
    assert all(sum(x*pow(q, i, p) for i, x in enumerate(diff)) % p == 0
               for q in (3, 9))
    print("canonical words (1=open, 0=close):", format(a, 'b'), format(b, 'b'))
    print("D20*(P_a-P_b), all nonzero coefficients by degree:",
          {i: x for i, x in enumerate(diff) if x})
```
