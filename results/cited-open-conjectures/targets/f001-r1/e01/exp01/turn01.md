```python
from itertools import product
from functools import cache
from collections import defaultdict
from math import comb

EMPTY = ((), 0, False)

@cache
def transitions(state, d):
    older, newest, prev_swap = state
    counts = older + (newest,)
    weights = defaultdict(lambda: defaultdict(int))
    # A source with m open units can terminate 0,...,m here.
    # Units of one source are indistinguishable; different sources are not.
    for end in product(*(range(m + 1) for m in counts)):
        rem = tuple(sorted(m - r for m, r in zip(counts, end) if m > r))
        p = sum(r > 0 for r in end)       # one (1+t) per used edge
        shift = int(prev_swap and end[-1] == 0)
        sign = -1 if prev_swap else 1     # reversed edge: -t or -(1+t)
        for swap in (False, True):
            if swap and prev_swap:
                continue
            new = d - 2 * swap - sum(rem)
            if new < 0:
                continue
            W = weights[(rem, new, swap)]
            for j in range(p + 1):
                W[j + shift] += sign * comb(p, j)
    return tuple((s, tuple(sorted(w.items()))) for s, w in weights.items())

def step(V, d):
    out = {}
    for state, P in V.items():
        for dest, W in transitions(state, d):
            Q = out.setdefault(dest, [])
            need = len(P) + W[-1][0] - len(Q)
            if need > 0:
                Q.extend([0] * need)
            for k, a in W:
                for i, x in enumerate(P, k):
                    Q[i] += a * x
    return out

words = [w for length in range(1, 5) for w in product((2, 3), repeat=length)]
seen = set()
degree = defaultdict(list)
first_negative = None
holes = slots = raw = 0
minimum = None
examples = {}

for word in words:
    V = step({EMPTY: [1]}, 2)
    interior = ()
    for m in range(1, 62):
        d = word[(m - 1) % len(word)]
        V = step(V, d)
        interior += (d,)
        n = m + 3
        if n < 8:
            continue
        raw += 1
        if interior in seen:
            continue
        seen.add(interior)
        # Last nonzero-width cut, then close every remaining edge at vertex n.
        terminal = step(step(V, 2), 0)
        assert set(terminal) == {EMPTY}
        P = terminal[EMPTY]
        while P and P[-1] == 0:
            P.pop()
        assert P and P[0] > 0
        degree[n].append(len(P) - 1)
        slots += len(P)
        holes += P.count(0)
        minimum = min(P) if minimum is None else min(minimum, min(P))
        for k, a in enumerate(P):
            if a < 0:
                key = (n, len(word), word, k)
                if first_negative is None or key < first_negative[0]:
                    first_negative = (key, a, tuple(P))
                break
        if n in (8, 64) and word in ((2,), (3,), (2, 3)):
            examples[n, word] = (P if n == 8 else
                                 (len(P)-1, P[0], P[-2], P[-1]))

print("word/length cases, distinct cut profiles:", raw, len(seen))
print("coefficients through true degree, internal zeros, minimum:", slots, holes, minimum)
print("first negative (ordered by n, word length, word, k):", first_negative)
for n in (8, 9, 16, 32, 64):
    print("n, distinct profiles, min/max degree:", n, len(degree[n]),
          min(degree[n]), max(degree[n]))
for key in sorted(examples):
    print("example", key, examples[key])
```
