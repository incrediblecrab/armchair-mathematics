```python
from functools import lru_cache
from itertools import product, permutations
from collections import Counter
from time import monotonic

C = list(dict.fromkeys(tuple(s*x for x in c)
                       for s in (1, -1) for c in product(range(3), repeat=3)))
index = {c: k for k, c in enumerate(C)}
perms = [tuple(index[tuple(c[i] for i in p)] for c in C)
         for p in permutations(range(3))]

# Independent of the packed frontier engine: enumerate ownership masks directly.
# At h=1 a row sees all nonzeros as units. Its slope sees only high units.
# A largest eligible item simultaneously maximizes both projected repairs.
@lru_cache(None)
def profiles(row):
    result = []
    for mask in range(1 << len(row)):
        d = [0, 0]
        r = [0, 0]
        for t, x in enumerate(row):
            own = (mask >> t) & 1
            for k in range(abs(x)):
                v = 1 if x > 0 else -1
                d[k] += v * (1 - 3*own)
                if (own and v < 0) or (not own and v > 0):
                    r[k] = 1
            if any(d[k] > 3*r[k] for k in (0, 1)):
                result.append(None)
                break
        else:
            result.append((d[0], d[0]-3*r[0], d[1], d[1]-3*r[1]))
    return result

def le(x, y):
    for a, b in zip(x, y):
        if a > b:
            return False
    return True

@lru_cache(None)
def frontier(w):
    rows = [profiles(tuple(C[c][i] for c in w)) for i in range(3)]
    full = (1 << len(w)) - 1
    states = set()
    for a, x in enumerate(rows[0]):
        if x is None:
            continue
        rem = full ^ a
        b = rem
        while True:
            y, z = rows[1][b], rows[2][rem ^ b]
            if y is not None and z is not None:
                states.add(x + y + z)
            if not b:
                break
            b = (b - 1) & rem
    f = []
    for s in sorted(states):
        if not any(le(v, s) for v in f):
            f.append(s)
    return tuple(f)

def covers(f, g):
    return all(any(le(s, t) for s in f) for t in g)

def run(sym):
    start = monotonic()
    words, targets, generators = [()], [frontier(())], [()]
    edges = 0
    mx = 0
    for w in generators:
        for c in range(53):
            u = w + (c,)
            f = frontier(u)
            edges += 1
            mx = max(mx, len(f))
            if not f:
                print("EMPTY RATIO-UNIFORM FRONTIER (not a counterexample)", u)
                return
            if any(covers(f, g) for g in targets):
                continue
            generators.append(u)
            orbit = [tuple(p[k] for k in u) for p in perms] if sym else [u]
            for v in dict.fromkeys(orbit):
                if v not in words:
                    words.append(v)
                    targets.append(frontier(v))
            if len(words) > 4000 or len(u) > 9:
                print("CAP", sym, len(words), len(u), flush=True)
                return
    # Check every labeled edge, including symmetry images not used for discovery.
    checked = 0
    for w in words:
        for c in range(53):
            f = frontier(w + (c,))
            assert f and any(covers(f, g) for g in targets)
            checked += 1
    print("orbit discovery" if sym else "labeled discovery",
          "CLOSED; generators", len(generators), "refs", len(words),
          "ref depths", sorted(Counter(map(len, words)).items()),
          "discovery edges", edges, "verified labeled edges", checked,
          "largest discovery frontier", mx, "seconds", round(monotonic()-start, 2),
          flush=True)
    if sym:
        print("orbit generators (zero-based column IDs):", generators, flush=True)

run(False)
run(True)
```
