```python
from collections import Counter
from itertools import combinations, combinations_with_replacement

m, n = 14, 27
site_red = [[min(abs(i-j), m-abs(i-j)) <= 2 for j in range(m)]
            for i in range(m)]

def longest(x):
    # For endpoints i<j, deleting i from a path starting i,j leaves
    # a path starting at j in (i,j]. Deleting j gives the mirror recurrence.
    # Process increasing spans so both maxima use only smaller spans.
    left, right = [1]*len(x), [1]*len(x)
    for span in range(1, len(x)):
        for i in range(len(x)-span):
            j = i + span
            if site_red[x[i]][x[j]]:
                a, b = 1 + right[j], 1 + left[i]
                left[i] = max(left[i], a)
                right[j] = max(right[j], b)
    return max(left), max(right)

def word(w, cut):
    x = [i for i, size in enumerate(w) for _ in range(size)]
    return x[cut:] + x[:cut]

hist = {"between": Counter(), "inside": Counter()}
orient = Counter()
seen = set()
best = n + 1
example = None
slacks = 0

for units in combinations_with_replacement(range(m), 3):
    slacks += 1
    s = [units.count(i) for i in range(m)]
    # w[i+3]-w[i] = s[i]-s[i+1]; determine w relative to w[0].
    d = [0]*m
    i = 0
    for _ in range(m-1):
        j = (i+3) % m
        d[j] = d[i] + s[i] - s[(i+1) % m]
        i = j
    shift, rem = divmod(n-sum(d), m)
    if rem:
        continue
    w = tuple(v+shift for v in d)
    if min(w) < 0:
        continue
    assert sum(w) == n and all(
        sum(w[(i+k) % m] for k in range(3)) == 6-s[i] for i in range(m))
    assert w not in seen
    seen.add(w)
    for cut in range(n):
        x = word(w, cut)
        a, b = longest(x)
        score = max(a, b)
        hist["inside" if x[0] == x[-1] else "between"][score] += 1
        orient[a >= 7, b >= 7] += 1
        if score < best:
            best, example = score, (w, cut, a, b)

assert slacks == 560 and sum(map(sum, (h.values() for h in hist.values()))) == n*len(seen)
print("slacks, feasible labeled occupancies, vertex cuts:", slacks, len(seen), n*len(seen))
for kind, h in hist.items():
    print(kind, "longest red order -> cuts:", sorted(h.items()))
print("contains P7 (ordinary, reflected) -> cuts:", sorted(orient.items()))
print("triple-cap-six minimum:", best)
w, cut, a, b = example
print("attaining weights, zero-based cut, orientation maxima:", w, cut, (a, b))

x = word(w, cut)
r = [[i != j and site_red[x[i]][x[j]] for j in range(n)] for i in range(n)]
counts, first = [0, 0], [None, None]
for p in combinations(range(n), 7):
    i,j,k,l,t,u,v = p
    for h, path in enumerate(((i,v,j,u,k,t,l), (v,i,u,j,t,k,l))):
        if all(r[a][b] for a,b in zip(path, path[1:])):
            counts[h] += 1
            if first[h] is None:
                first[h] = path
blue = sum(not (r[i][j] or r[j][k] or r[k][l] or r[l][t] or r[t][i])
           for i,j,k,l,t in combinations(range(n), 5))
print("direct subset counts on attaining cut: red P7 by orientation, blue C5:", counts, blue)
print("first red paths in traversal order:", first)
assert blue == 0 and [c > 0 for c in counts] == [z >= 7 for z in example[2:]]

# Beyond the cap-six search, a triple of size >=7 forces a red K7.
# This packing, with four mutually separated occupied sites, attains seven.
w7 = tuple({0:7, 3:7, 6:7, 9:6}.get(i, 0) for i in range(m))
assert longest(word(w7, 0)) == (7, 7)
print("minimum including over-capacity packings:", min(best, 7))
```
