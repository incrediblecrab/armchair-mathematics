```python
from collections import Counter, defaultdict
from functools import cache

S = "abc"

# Alternating syllables from {a,ba} and {c,bc}, followed by an optional b.
# Right multiplication changes normal-form length by one, so these words are reduced.
@cache
def right(u, s):
    if s == "b":
        return u[:-1] if u.endswith("b") else u + "b"
    if u.endswith(s):
        return u[:-1]
    if u.endswith(s + "b"):
        if u.endswith("b" + s + "b"):
            return u[:-3] + s + "b"
        return u[:-2] + "b" + s + "b"
    return u + s

@cache
def normal(word):
    u = ""
    for s in word:
        u = right(u, s)
    return u

@cache
def inv(u):
    return normal(u[::-1])

@cache
def down(u):
    # Strong exchange: keep the endpoint even if the deletion word is nonreduced.
    ds = tuple(normal(u[:i] + u[i+1:]) for i in range(len(u)))
    assert len(set(ds)) == len(u) and all(len(v) < len(u) for v in ds)
    return ds

def embedding(x, word):
    indices = []
    for i in reversed(range(len(word))):
        y = right(x, word[i])
        if len(y) < len(x):
            x = y
            indices.append(i + 1)
    assert not x
    return indices[::-1]

ball = [{""}]
for k in range(1, 18):
    ball.append({v for u in ball[-1] for s in S
                 if len(v := right(u, s)) == k})

tops = {}
for layer in ball[:9]:
    for v in sorted(layer):
        for s in S:
            p = v + s + v[::-1]
            w = normal(p)
            if len(w) == len(p):
                tops.setdefault(w, p)
assert set(tops) == {u for layer in ball[1:] for u in layer if inv(u) == u}
print("distinct reflection tops by length:", sorted(Counter(map(len, tops)).items()))

ranks = (6, 8)
stats = {r: Counter() for r in ranks}
hist_zero = {r: Counter() for r in ranks}
hist_all = {r: Counter() for r in ranks}
start_defects_when_above = {r: Counter() for r in ranks}
examples = {}

for w in sorted(tops, key=lambda u: (len(u), u)):
    L = len(w)
    R = min(8, L)
    layers = [{w}] + [set() for _ in range(R)]
    up = defaultdict(list)
    for k in range(R):
        for y in layers[k]:
            for v in down(y):
                j = L - len(v)
                if j <= R:
                    up[v].append(y)
                    if j == k + 1:
                        layers[j].add(v)

    def defect(y):
        return len(y) + len(up[y]) - L

    # nearest[y] is a positive reflection weakly above y of minimum length.
    # Propagate through ALL covers, irrespective of whether the vertex is fixed.
    nearest = {}
    for k, layer in enumerate(layers):
        for x in sorted(layer):
            z = min((nearest[y] for y in up[x]
                     if len(y) == len(x) + 1 and y in nearest),
                    key=lambda u: (len(u), u), default=None)
            if z is not None:
                nearest[x] = z
            if not x or inv(x) != x:
                continue
            qx = defect(x)
            assert qx >= 0 and qx % 2 == 0
            if qx:
                nearest[x] = x
            if k not in ranks:
                continue
            st = stats[k]
            st["starts"] += 1
            st["zero_starts"] += int(qx == 0)
            if z is None:
                continue
            st["strict_positive_reflection_above"] += 1
            st["zero_with_strict_positive_reflection_above"] += int(qx == 0)
            start_defects_when_above[k][qx] += 1
            U = set(up[x])
            reps = sorted(y for y in U if y < inv(y))
            assert len(U) == len(up[x]) == k + qx == 2 * len(reps)
            assert all(inv(y) in U for y in reps)
            pairs = [(y, inv(y), L + defect(y)) for y in reps]
            detectors = sum(d > L for _, _, d in pairs)
            hist_all[k][detectors] += 1
            if qx == 0:
                hist_zero[k][detectors] += 1
            score = (qx, detectors, L, x, w)
            if k not in examples or score < examples[k][0]:
                examples[k] = (score, {
                    "w_palindrome": tops[w], "x": x, "z": z,
                    "lengths_x_z_w": (len(x), len(z), L),
                    "degrees_x_z_w": (L + qx, L + defect(z), L),
                    "x_positions_in_z": embedding(x, z),
                    "z_positions_in_w_palindrome": embedding(z, tops[w]),
                    "upward_inverse_pairs_with_degree": pairs,
                })

for r in ranks:
    print("corank", r)
    for key in ("starts", "zero_starts", "strict_positive_reflection_above",
                "zero_with_strict_positive_reflection_above"):
        print(" ", key, stats[r][key])
    print("  start defect histogram given positive reflection strictly above:",
          sorted(start_defects_when_above[r].items()))
    print("  detecting-pair histogram given positive reflection strictly above:",
          sorted(hist_all[r].items()))
    print("  same histogram restricted to zero starts:",
          {i: hist_zero[r][i] for i in range(1 + r // 2)})
    if r in examples:
        print("  example minimizing (start defect, detecting pairs, top length):",
              examples[r][1])
```
