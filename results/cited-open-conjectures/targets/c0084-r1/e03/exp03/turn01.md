```python
from functools import cache
from itertools import product
from collections import Counter

# Coordinates of w^{-1} rho on the four simple coroots, with rho regular
# dominant. Right multiplication by s acts on these coordinates by s.
e = (1, 1, 1, 1)

@cache
def step(v, s):
    a, b, c, d = v
    if s == "a": return (-a, b+a, c, d+2*a)
    if s == "b": return (a+b, -b, c+b, d)
    if s == "c": return (a, b+2*c, -c, d+c)
    if s == "d": return (a+4*d, b, c+d, -d)
    raise ValueError(s)

@cache
def value(word):
    return step(value(word[:-1]), word[-1]) if word else e

@cache
def red(v):
    if v == e:
        return ""
    s = next(s for s, h in zip("abcd", v) if h < 0)
    return red(step(v, s)) + s

@cache
def down(v):
    r = red(v)
    ys = tuple(value(r[:i] + r[i+1:]) for i in range(len(r)))
    assert len(set(ys)) == len(r)
    assert all(len(red(y)) < len(r) for y in ys)
    return ys

def maximal(v):
    return v[1] < 0 and v[2] < 0

def lift(v):
    while not maximal(v):
        v = step(v, "b" if v[1] > 0 else "c")
    return v

left = ("a", "ba", "cba", "bcba", "abcba")
right = tuple(r.translate(str.maketrans("abcd", "dcba")) for r in left)
factors = (left, right)
seen = set()

for k, expected in ((2, 48), (3, 144), (4, 244)):
    counts, detectors = Counter(), Counter()
    best_key = best = None
    for indices in product(range(5), repeat=k):
        if sum(i+1 for i in indices) > 9:
            continue
        for first in range(2):
            u = "".join(factors[(first+j) % 2][i] for j, i in enumerate(indices))
            r = u + "bcbc"
            w, L = value(r), len(r)
            assert all(value(u)[i] > 0 for i in (1, 2))
            assert maximal(w) and len(red(w)) == L and w not in seen
            seen.add(w)

            I = {e}
            for s in r:
                I |= {step(v, s) for v in I}
            up = {v: [] for v in I}
            for y in I:
                for v in down(y):
                    up[v].append(y)
            degree = {v: len(down(v)) + len(up[v]) for v in I}
            M = {v for v in I if maximal(v)}
            assert len(I) == 8*len(M) and min(degree.values()) == degree[w] == L
            assert all(degree[step(v, s)] == degree[v] for v in I for s in "bc")

            # Saturated Bruhat chains are present in up, so this searches
            # all comparable witnesses, including nonmaximal ones.
            witness = {}
            for v in sorted(I, key=lambda p: len(red(p)), reverse=True):
                if degree[v] > L:
                    witness[v] = v
                else:
                    for y in up[v]:
                        if y in witness:
                            witness[v] = witness[y]
                            break

            counts["tops"] += 1
            counts["tops_with_positive_defect"] += max(degree.values()) > L
            counts["maximal_pairs"] += len(M)
            counts["zero_maximal_starts"] += sum(degree[x] == L for x in M)
            counts["increasing_maximal_edges"] += sum(
                degree[y] > degree[x] for x in M for y in up[x] if y in M)
            eligible = [x for x in M if degree[x] == L and x in witness]
            counts["tops_with_eligible_start"] += bool(eligible)
            counts["eligible_starts"] += len(eligible)
            for x in eligible:
                ns = sorted((y for y in up[x] if y in M),
                            key=lambda y: (len(red(y)), red(y)))
                n = sum(degree[y] > L for y in ns)
                detectors[n] += 1
                counts["starts_losing_a_positive_neighbor"] += any(
                    y not in M and degree[y] > L for y in up[x])
                key = (n, L, len(red(x)), r, red(x))
                if best_key is None or key < best_key:
                    best_key = key
                    z = lift(witness[x])
                    assert degree[z] > L
                    best = dict(w=r, length_w=L, interval_size=len(I),
                                x=red(x), degree_x=degree[x],
                                z=red(z), degree_z=degree[z],
                                maximal_up_neighbors=[(red(y), degree[y]) for y in ns])
    assert counts["tops"] == expected
    print("blocks", k, dict(counts), "detector_histogram", dict(sorted(detectors.items())),
          "minimum", min(detectors) if detectors else "EMPTY", flush=True)
    if best is not None:
        print("candidate" if best_key[0] == 0 else "minimum example", best, flush=True)
assert len(seen) == 436
```
