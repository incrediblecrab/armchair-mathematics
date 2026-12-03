```python
from itertools import combinations, product
from collections import Counter

e = (1, 2, 3, 4)
x, z, w = (3, 2, 1, 4), (3, 1, 0, 6), (6, 4, -9, 9)

def step(u, s):
    if s == 0:
        return (u[3] - 4, u[1], u[2], u[0] + 4)
    v = list(u)
    v[s-1], v[s] = v[s], v[s-1]
    return tuple(v)

def evaluate(word):
    u = e
    for s in word:
        u = step(u, s)
    return u

# Find shortest words using only the four generators, not the claimed word or length.
word, layer = {e: ()}, [e]
while w not in word:
    new = []
    for u in layer:
        for s in range(4):
            v = step(u, s)
            if v not in word:
                word[v] = word[u] + (s,)
                new.append(v)
    layer = new

def length(u):
    return len(word[u])

def ideal(u):
    I = {e}
    for s in word[u]:
        I = I | {step(v, s) for v in I}
    return I

I = ideal(w)
print("BFS reduced word for w:", word[w])
print("lengths x,z,w:", tuple(map(length, (x,z,w))))
print("x<=z, z<=w, size of I_w:", x in ideal(z), z in I, len(I))

def maximal(u):
    return all(step(u,s) in word and length(step(u,s)) < length(u) for s in (1,2))

print("x,z,w maximal:", tuple(map(maximal, (x,z,w))))

# Inspect pairs of actual interval elements. A left affine transposition must
# exchange two value residue classes with opposite shifts and fix the other two.
pairs = list(combinations(range(4), 2))
def reflection_pair(u, v):
    changed = tuple(i for i in range(4) if u[i] != v[i])
    if len(changed) == 2:
        i, j = changed
        h = v[i] - u[j]
        if h % 4 == 0 and v[j] == u[i] - h:
            return changed
    return None

N = {u: {} for u in I}
for u, v in combinations(sorted(I), 2):
    p = reflection_pair(u, v)
    if p is not None:
        N[u][v] = N[v][u] = p

eligible = sorted(v for v in N[x] if length(v) > length(x) and maximal(v))
print("window, length, full degree, counts by position pair 12,13,14,23,24,34:")
for u in [x, z] + eligible:
    counts = Counter(N[u].values())
    print(u, length(u), len(N[u]), tuple(counts[p] for p in pairs))
print("all positive-defect neighbors of x:",
      sorted((v, length(v), len(N[v]), maximal(v)) for v in N[x] if len(N[v]) > length(w)))

# Audit the additional claims against the independently reconstructed graph.
claimed = (3,0,1,2)*3 + (0,1)
def at(positions):
    return evaluate(claimed[i-1] for i in positions)
print("claimed word and nested subword products:",
      evaluate(claimed), at((3,6,7,8,11)), at((7,8,11)))
C = tuple(map(max, zip(*I)))
ranges = [range(10 - sum(C) + c, c + 1) for c in C[:3]]
bounded = set()
for p in product(*ranges):
    u = p + (10-sum(p),)
    if u[3] <= C[3] and len({a % 4 for a in u}) == 4:
        bounded.add(u)
print("coordinate maxima, box equals ideal:", C, bounded == I)
print("degree formula holds throughout:", all(
    len(N[u]) == length(w) + (u[3] % 4 == 2) for u in I))
```
