```python
from functools import cache

letters = "abcd"
adj = ((1, 2, 3), (0, 2, 3), (0, 1), (0, 1))
E = (1, 1, 1, 1)

def step(h, s):
    v = list(h)
    v[s] = -h[s]
    for j in adj[s]:
        v[j] += h[s]
    return tuple(v)

@cache
def key(word):
    # Pairings of w^{-1} rho; their signs give right descents.
    return step(key(word[:-1]), letters.index(word[-1])) if word else E

def maximal(h):
    return h[2] < 0 and h[3] < 0

@cache
def deletions(word):
    return tuple(key(word[:i] + word[i+1:]) for i in range(len(word)))

def graph(W):
    words = {E: ""}
    for ch in W:
        s = letters.index(ch)
        fresh = {}
        for h, v in words.items():
            if h[s] > 0:
                k = step(h, s)
                if k not in words:
                    fresh[k] = v + ch
        words.update(fresh)
    up = {h: [] for h in words}
    for h, v in words.items():
        ds = deletions(v)
        assert len(set(ds)) == len(v)
        for k in ds:
            up[k].append(h)
    degree = {h: len(v) + len(up[h]) for h, v in words.items()}
    return words, up, degree

# Extract an illustrative failed counterexample from the same experiment.
# Prefer a surviving excluded witness, no positive eligible cover, and a
# genuinely interior insertion. Then prefer the shortest example.
best = None
for n in range(4, 17):
    p = ("abc" * 12)[-n:]
    W0 = p + "d"
    R0, U0, D0 = graph(W0)
    for cut in range(n):
        W1 = p[:cut] + "d" + p[cut:] + "d"
        R, U, D = graph(W1)
        if len(R[key(W1)]) != n + 2:
            continue
        assert maximal(key(W1)) and R0.keys() <= R.keys()
        for x in R0:
            if not maximal(x) or D0[x] != n+1 or D[x] != n+2:
                continue
            old = [y for y in U0[x] if maximal(y) and D0[y] > n+1]
            if not old:
                continue
            excl = [y for y in U0[x] if not maximal(y) and D0[y] > n+1 and D[y] > n+2]
            live = [y for y in U[x] if maximal(y) and D[y] > n+2]
            assert live
            jump = min(len(R[y]) - len(R[x]) for y in live)
            interior = any(ch in "ab" for ch in p[:cut]) and any(ch in "ab" for ch in p[cut:])
            score = (bool(excl), jump > 1, interior, any(D[y] == n+2 for y in old),
                     -n, -len(R[x]), -cut)
            if best is None or score > best[0]:
                z = min(excl or live, key=lambda y: (len(R[y]), R[y]))
                best = (score, W0, W1, x, z, cut)

assert best is not None
_, W0, W1, x, z, cut = best
R0, U0, D0 = graph(W0)
R, U, D = graph(W1)

# Independently count degrees by multiplying by actual LEFT reflections.
# Every edge label occurs as an inversion root of its higher endpoint.
def inversion_roots(v):
    for i, ch in enumerate(v):
        b = [int(ch == j) for j in letters]
        for j in reversed(v[:i]):
            s = letters.index(j)
            b[s] = sum(b[k] for k in adj[s]) - b[s]
        assert min(b) >= 0
        yield tuple(b)

roots = set().union(*(set(inversion_roots(v)) for v in R.values()))
left_index = {key(v[::-1]): h for h, v in R.items()}
assert len(left_index) == len(R)

def direct_neighbors(h):
    a = key(R[h][::-1])  # pairings of w rho
    result = {}
    for b in roots:
        pairing = sum(u*v for u, v in zip(a, b))
        Ab = tuple(2*b[i] - sum(b[j] for j in adj[i]) for i in range(4))
        image = tuple(u - pairing*v for u, v in zip(a, Ab))
        if image in left_index:
            k = left_index[image]
            assert k != h and k not in result
            result[k] = b
    assert len(result) == D[h]
    return result

def subpositions(h, W):
    pos = []
    for i in reversed(range(len(W))):
        s = letters.index(W[i])
        if h[s] < 0:
            pos.append(i+1)
            h = step(h, s)
    assert h == E
    return pos[::-1]

neighbors = direct_neighbors(x)
eligible = sorted((y for y in neighbors if maximal(y) and len(R[y]) > len(R[x])),
                  key=lambda y: (len(R[y]), R[y]))
assert set(eligible) == {y for y in U[x] if maximal(y)}
assert z in neighbors and len(R[z]) > len(R[x])
print("w0, w1, prefix length, |I(w1)|, number of left labels:",
      W0, W1, cut, len(R), len(roots))
print("x (word,length,old degree,new degree):", R[x], len(R[x]), D0[x], D[x])
print("z (word,length,old degree,new degree,left root,right descents):",
      R[z], len(R[z]), D0.get(z), len(direct_neighbors(z)), neighbors[z],
      "".join(letters[i] for i in range(4) if z[i] < 0))
print("positions x in z, z in w1:", subpositions(x, R[z]), subpositions(z, W1))
print("old positive eligible (word,old degree,new degree):",
      sorted((R0[y], D0[y], D[y]) for y in U0[x] if maximal(y) and D0[y] > len(W0)))
print("all eligible in w1 (word,jump,degree,left root):",
      [(R[y], len(R[y])-len(R[x]), len(direct_neighbors(y)), neighbors[y]) for y in eligible])
```
