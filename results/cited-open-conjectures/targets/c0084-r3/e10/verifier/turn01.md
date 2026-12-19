```python
from itertools import combinations, product

e = (1, 2, 3, 4)
x = (3, 2, 1, 4)
w = (6, 4, -9, 9)
J = (1, 2)

def simple(u, s):
    if s == 0:
        return (u[3] - 4, u[1], u[2], u[0] + 4)
    v = list(u)
    v[s-1], v[s] = v[s], v[s-1]
    return tuple(v)

def reflect(u, i, j, k):
    v = list(u)
    v[i], v[j] = u[j] + 4*k, u[i] - 4*k
    return tuple(v)

z = reflect(x, 1, 3, -1)  # zero-based positions 2 and 4 in the window
for u in (x, z, w):
    assert sum(u) == 10 and len({a % 4 for a in u}) == 4

# Breadth-first search gives Coxeter lengths and reduced words without a length formula.
words = {e: ()}
layer = [e]
def advance(layer):
    new = []
    for u in layer:
        for s in range(4):
            v = simple(u, s)
            if v not in words:
                words[v] = words[u] + (s,)
                new.append(v)
    return new

while w not in words:
    layer = advance(layer)
advance(layer)  # include all simple neighbors of all vertices of length <= length(w)

def length(u):
    return len(words[u])

def ideal(u):
    I = {e}
    for s in words[u]:
        I |= {simple(v, s) for v in I}
    return I  # subword criterion

I = ideal(w)
def maximal(u):
    return all(length(simple(u, s)) < length(u) for s in J)

pairs = tuple(combinations(range(4), 2))
def neighbors(u):
    result = {}
    for v in I:
        diff = tuple(i for i in range(4) if u[i] != v[i])
        if len(diff) != 2:
            continue
        i, j = diff
        k, rem = divmod(v[i] - u[j], 4)
        if rem == 0 and reflect(u, i, j, k) == v:
            result[v] = (i, j, k)
    return result

Nx = neighbors(x)
eligible = sorted((v for v in Nx if maximal(v) and length(v) > length(x)),
                  key=lambda v: (length(v), v))
print("w reduced word:", words[w], "length:", length(w), "ideal size:", len(I))
print("x,z in I_w; x in I_z; x != z:", x in I, z in I, x in ideal(z), x != z)
print("x,w,z in M_J:", *(maximal(u) for u in (x, w, z)))
print("all k at x by pair 12,13,14,23,24,34:",
      [sorted(k for i,j,k in Nx.values() if (i,j) == p) for p in pairs])
for label, u in [('x', x), ('z', z)] + [('eligible', v) for v in eligible]:
    N = neighbors(u)
    counts = tuple(sum((i,j) == p for i,j,k in N.values()) for p in pairs)
    print(label, u, "length", length(u), "pair counts", counts,
          "degree", len(N), "defect", len(N) - length(w))

# Independently check whether the coordinate bounds describe the entire ideal.
B = tuple(max(u[i] for u in I) for i in range(4))
slack = sum(B) - 10
box = set()
for a,b,c in product(range(slack + 1), repeat=3):
    d = slack - a - b - c
    if d >= 0:
        u = tuple(h-t for h,t in zip(B, (a,b,c,d)))
        if len({v % 4 for v in u}) == 4:
            box.add(u)
print("coordinate maxima:", B, "bounded windows equal subword ideal:", box == I)
```
