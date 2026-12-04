```python
from collections import defaultdict
from functools import lru_cache
from itertools import product

# Parent: vertices 0,...,s+2, joined at distances 1,2,3.
# Start with outer face 012; stack vertex i into (i-3,i-2,i-1).
# At a slit tip (p,p+1), "2" advances two indices, "3" advances
# three, and "*" is a three-step with one extra triangular side pocket.
def chain(word):
    s = sum(2 if a == "2" else 3 for a in word)
    n = s + 3
    faces = [(0, 1, 2), (s, s+1, s+2)]
    for p in range(s):
        faces.extend([(p, p+1, p+3), (p, p+2, p+3)])
    sides = defaultdict(list)
    for i, (a, b, c) in enumerate(faces):
        for e in [(a, b), (a, c), (b, c)]:
            sides[e].append(i)
    assert all(len(fs) == 2 for fs in sides.values())
    outer, deleted = {0}, set()

    def absorb(e):
        f, g = sides[e]
        assert (f in outer) != (g in outer)
        outer.update((f, g))
        deleted.add(e)

    p = 0
    for a in word:
        assert a in "23*"
        absorb((p, p+1))
        if a in "2*":
            absorb((p, p+3))  # For "2" the far end is in the next block.
        if a in "3*":
            absorb((p+1, p+3))
        p += 2 if a == "2" else 3
    absorb((s, s+1))  # Open the terminal cap.
    assert 1 in outer and len(outer) == len(deleted) + 1
    N = [set() for _ in range(n)]
    for a, b in sides.keys() - deleted:
        N[a].add(b)
        N[b].add(a)
    return N

# A frontier entry uses six bits: two for its color, four for its
# processed open-neighborhood mask. r selects the preceding neighbors,
# with bit 0 for the most recent. Counts are color-independent.
@lru_cache(maxsize=65536)
def transitions(k, r, need):
    a, b, c = k >> 12, (k >> 6) & 63, k & 63
    m = ((1 << (a >> 4) if r & 4 else 0) |
         (1 << (b >> 4) if r & 2 else 0) |
         (1 << (c >> 4) if r & 1 else 0))
    out = []
    for x in range(4):  # No properness restriction.
        h = 1 << x
        am = (a & 15) | (h if r & 4 else 0)
        bn = b | (h if r & 2 else 0)
        cn = c | (h if r & 1 else 0)
        out.append(((bn << 12) | (cn << 6) | (x << 4) | m,
                    int(am.bit_count() < need)))
    return out

def deficiency(N, colors):
    return sum(len({colors[j] for j in ns}) < min(3, len(ns)) for ns in N)

def minimum(N, trace=False):
    n = len(N)
    dp = {0: 0}
    history = []
    counts = [0, 0, 0]
    for i, ns in enumerate(N):
        r = sum(1 << (i-1-j) for j in ns if j < i)
        assert r < 8
        counts = [min(3, d + bool(r & bit)) for d, bit in zip(counts, (4, 2, 1))]
        need = counts.pop(0)
        counts.append(r.bit_count())
        assert need == (min(3, len(N[i-3])) if i >= 3 else 0)
        nxt, pred = {}, {}
        for k, v in dp.items():
            for l, cost in transitions(k, r, need):
                z = v + cost
                if z < nxt.get(l, n+1):
                    nxt[l] = z
                    if trace:
                        pred[l] = k
        dp = nxt
        if trace:
            history.append(pred)
    assert counts == [min(3, len(ns)) for ns in N[-3:]]
    val, k = min((z + sum(((k >> shift) & 15).bit_count() < d
                          for shift, d in zip((12, 6, 0), counts)), k)
                 for k, z in dp.items())
    witness = None
    if trace:
        witness = []
        for pred in reversed(history):
            witness.append((k >> 4) & 3)
            k = pred[k]
        witness.reverse()
        assert deficiency(N, witness) == val
    return val, witness

words = ["".join(w) for k in (1, 2, 3) for w in product("23*", repeat=k)]
words += ["22**3", "2*233*"]
for exponent in (1, 2, 8):
    histogram, worst = defaultdict(int), (-1, "")
    for w in words:
        N = chain(w * exponent)
        val, _ = minimum(N)
        histogram[val] += 1
        inherited = deficiency(N, [i % 4 for i in range(len(N))])
        worst = max(worst, (inherited, w))
        if val:
            print("POSITIVE", repr(w), exponent, "n", len(N), "minimum", val, flush=True)
            print("adjacency", [sorted(ns) for ns in N])
            raise SystemExit
    print("exponent", exponent, "words", len(words), "minimum histogram", dict(histogram),
          "worst inherited (deficiency, word)", worst, flush=True)

w, e = worst[1], 3
N = chain(w * e)
val, colors = minimum(N, trace=True)
print("witness: word", repr(w), "exponent", e, "n", len(N), "minimum", val,
      "inherited", deficiency(N, [i % 4 for i in range(len(N))]),
      "colors", "".join(map(str, colors)))
```
