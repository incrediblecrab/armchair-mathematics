```python
from bisect import bisect_right
from collections import Counter, defaultdict
from functools import cache
from itertools import combinations
from math import prod
import numpy as np

p = 998244353
N = 2144505
size, children, levels = [], [], {}

def forests(mass, stop, low=0):
    if mass == 0:
        yield ()
        return
    for b in range(low, stop):
        s = size[b]
        if s > mass:
            break
        if s == mass:
            yield (b,)
        elif 2*s <= mass:
            for tail in forests(mass-s, stop, b):
                yield (b,) + tail

for s in range(1, 11):
    lo = len(size)
    new = list(forests(s-1, lo))
    children.extend(new)
    size.extend([s] * len(new))
    levels[s] = lo, len(size)
counts = [hi-lo for lo, hi in levels.values()]
assert counts == [1, 1, 2, 4, 9, 20, 48, 115, 286, 719]
print("rooted counts:", counts, "total:", sum(counts), flush=True)

def branch_product(bs, factors):
    a = [1]
    for b in bs:
        f = factors[b]
        c = [0] * (len(a)+len(f)-1)
        for i, x in enumerate(a):
            for j, y in enumerate(f):
                c[i+j] += x*y
        a = [v % p for v in c]
    return a

def specialize(a, inv, shift=0):
    # Apply L to u^(1+shift) times the polynomial a.
    return sum(x*inv[i+1+shift] for i, x in enumerate(a)) % p

def prepare(q):
    inv = [0] + [pow((1-pow(q, j, p)) % p, -1, p) for j in range(1, 22)]
    factors = []
    for bs in children:
        a = branch_product(bs, factors)
        factors.append([specialize(a, inv)] + [(-x) % p for x in a])
    return factors, inv

f3, inv3 = prepare(3)
values = np.empty(N, dtype=np.int64)
starts, contexts = [], []
n = 0

# Remove the largest branch ID from the multiset. For each remaining
# forest, evaluate every admissible last branch by one matrix-vector product.
for s, (lo, hi) in levels.items():
    rows = np.array(f3[lo:hi], dtype=np.int64)
    for bs in forests(20-s, hi):
        first = max(lo, bs[-1])
        a = branch_product(bs, f3)
        w = np.array([specialize(a, inv3, j) for j in range(s+1)], dtype=np.int64)
        end = n + hi-first
        # Reduce each product before summing, so no int64 sum can overflow.
        values[n:end] = ((rows[first-lo:] * w) % p).sum(axis=1) % p
        starts.append(n)
        contexts.append((bs, first))
        n = end
assert n == N
print("centroid codes:", n, flush=True)

def decode(i):
    k = bisect_right(starts, i)-1
    bs, first = contexts[k]
    return bs + (first+i-starts[k],)

@cache
def code(bs):
    return "(" + "".join(sorted(code(children[b]) for b in bs)) + ")"

order = np.argsort(values)
v = values[order]
hits = np.flatnonzero(v[1:] == v[:-1])
runs = np.split(hits, np.flatnonzero(np.diff(hits) != 1)+1)
f243, inv243 = prepare(243)
hist, survivors = Counter(), []
delta, pairs, cross_size = 1, 0, 0

for run in runs:
    if not len(run):
        continue
    ids = order[run[0]:run[-1]+2]
    trees = [decode(int(i)) for i in ids]
    hist[len(ids)] += 1
    seconds = []
    for i, bs in zip(ids, trees):
        assert specialize(branch_product(bs, f3), inv3) == int(values[i])
        seconds.append(specialize(branch_product(bs, f243), inv243))
    for i, j in combinations(range(len(ids)), 2):
        pairs += 1
        cross_size += tuple(size[b] for b in trees[i]) != tuple(size[b] for b in trees[j])
        d = (seconds[i]-seconds[j]) % p
        delta = delta*d*d % p
        if d == 0:
            survivors.append((trees[i], trees[j]))

print("distinct at 3:", N-len(hits), "nonsingleton class histogram:", dict(sorted(hist.items())))
print("tied pairs at 3:", pairs, "of which different branch-size multisets:", cross_size)
print("product of squared differences at 243 mod p:", delta, "double ties:", len(survivors))

# Independent edge-subset certificate if any pair survives both evaluations.
@cache
def cut_profile(bs):
    states = {(1, ()): 1}
    for b in bs:
        nxt = defaultdict(int)
        for (r, rest), x in states.items():
            for (t, other), y in cut_profile(children[b]).items():
                both = rest + other
                nxt[r, tuple(sorted(both+(t,)))] += x*y
                nxt[r+t, tuple(sorted(both))] -= x*y
        states = nxt
    return states

@cache
def numerator(bs):
    D = [1]
    for s in range(1, 22):
        D = [x-y for x, y in zip(D+[0]*s, [0]*s+D)]
    partitions = Counter()
    for (r, rest), x in cut_profile(bs).items():
        partitions[tuple(sorted(rest+(r,)))] += x
    out = [0]*211
    for part, x in partitions.items():
        a = D.copy()
        for s in part:
            for k in range(s, len(a)):
                a[k] += a[k-s]
            assert not any(a[-s:])
            del a[-s:]
        assert len(a) == len(out)
        for k, y in enumerate(a):
            out[k] += x*y
    for q, f, inv in [(3, f3, inv3), (243, f243, inv243)]:
        lhs = sum(y*pow(q, k, p) for k, y in enumerate(out)) % p
        den = prod((1-pow(q, j, p)) % p for j in range(1, 22)) % p
        assert lhs == den*specialize(branch_product(bs, f), inv) % p
    return out

exact = 0
for a, b in survivors:
    assert code(a) != code(b)
    A, B = numerator(a), numerator(b)
    if A == B:
        exact += 1
        print("COUNTEREXAMPLE centroid parenthesis codes:", code(a), code(b))
        print("common D21*S coefficients, constant first:", A)
    else:
        k = next(k for k in range(211) if A[k] != B[k])
        print("double tie rejected:", code(a), code(b), "first unequal coefficient:", k, A[k], B[k])
print("exact collisions:", exact)
```
