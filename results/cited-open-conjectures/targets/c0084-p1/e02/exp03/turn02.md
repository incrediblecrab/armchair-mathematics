```python
from collections import Counter
from functools import cache
from itertools import product

letters = "abcd"
I = tuple(tuple(int(i == j) for i in range(4)) for j in range(4))
mat = [I]
index = {I: 0}

@cache
def mul(x, i):
    A = mat[x]
    u = A[i]
    B = tuple(tuple(-v for v in u) if j == i else
              A[j] if {i, j} == {2, 3} else
              tuple(p + q for p, q in zip(A[j], u)) for j in range(4))
    if B not in index:
        index[B] = len(mat)
        mat.append(B)
    return index[B]

@cache
def word(x):
    if not x:
        return ()
    i = max(i for i, col in enumerate(mat[x]) if max(col) <= 0)
    return word(mul(x, i)) + (i,)

def val(r):
    x = 0
    for i in r:
        x = mul(x, i)
    return x

def name(x):
    return "".join(letters[i] for i in word(x)) or "e"

def length(x):
    return len(word(x))

@cache
def mask(x):
    return sum(1 << (i-2) for i in (2, 3) if max(mat[x][i]) <= 0)

def top(x):
    return max((x, mul(x, 2), mul(x, 3), mul(mul(x, 2), 3)), key=length)

@cache
def down(x):
    if not x:
        return ()
    i = word(x)[-1]
    p = mul(x, i)
    return (p,) + tuple(mul(y, i) for y in down(p))

def graph(w):
    V = {0}
    for i in word(w):
        V |= {mul(x, i) for x in V}
    up = {x: [] for x in V}
    for y in V:
        D = down(y)
        assert len(set(D)) == length(y)
        for x in D:
            up[x].append(y)
    deg = {x: length(x) + len(up[x]) for x in V}
    above = {x for x in V if deg[x] > length(w)}
    for y in sorted(V, key=length, reverse=True):
        if y in above:
            above.update(x for x in down(y) if length(x) == length(y) - 1)
    return up, deg, above

blocks = ("abc", "bac", "abd", "bad")
tops = {}
for k in (3, 4):
    for parts in product(blocks, repeat=k):
        s = "".join(parts)
        if "c" in s and "d" in s:
            w = top(val(map(letters.index, s)))
            tops.setdefault(w, parts)

def orbit_key(w, x):
    return min((name(val(p[i] for i in word(w))), name(val(p[i] for i in word(x))))
               for p in ((0,1,2,3), (1,0,2,3), (0,1,3,2), (1,0,3,2)))

gap_hist = Counter()
exceptional = {}
for w in tops:
    up, deg, above = graph(w)
    L = length(w)
    for x in above:
        if mask(x) != 3 or deg[x] != L:
            continue
        eligible = [z for z in up[x] if mask(z) == 3 and deg[z] > L]
        gap = min((length(z) - length(x) for z in eligible), default=None)
        gap_hist[gap] += 1
        if gap != 1:
            exceptional.setdefault(orbit_key(w, x), []).append((w, x))

print("Minimum length gap to a positive eligible upward neighbor:", dict(gap_hist))
print("Non-cover cases modulo the independent diagram swaps:")
for key, pairs in sorted(exceptional.items()):
    print(key, "orbit size in the search", len(pairs))

# Independently count reflections for each displayed degree. Every edge label
# occurs as a prefix inversion root of its upper endpoint's reduced word.
cartan = tuple(tuple(2 if i == j else 0 if {i,j} == {2,3} else -1
                     for j in range(4)) for i in range(4))
def root_catalogue(V):
    roots = set()
    for z in V:
        p = 0
        for i in word(z):
            roots.add(mat[p][i])
            p = mul(p, i)
    assert all(min(b) >= 0 and max(b) > 0 for b in roots)
    return {b: tuple(sum(b[i]*cartan[i][j] for i in range(4))
                     for j in range(4)) for b in roots}

def reflected_neighbors(z, V, roots):
    ans = {}
    for b, f in roots.items():
        cols = []
        for u in mat[z]:
            k = sum(a*v for a, v in zip(f, u))
            cols.append(tuple(v-k*a for v, a in zip(u, b)))
        y = index.get(tuple(cols))
        if y in V:
            assert y not in ans
            ans[y] = b
    return ans

for key in sorted(exceptional):
    w, x = (val(map(letters.index, s)) for s in key)
    up, deg, above = graph(w)
    roots = root_catalogue(up)
    nx = reflected_neighbors(x, up, roots)
    assert set(nx) == set(down(x)) | set(up[x])
    print("blocks", tops[w], "w", name(w), "x", name(x), "|I_w|", len(up),
          "edges", sum(map(len, up.values())), "distinct reflection labels", len(roots))
    print("role word length J-descents full-degree defect root-from-x")
    for role, z in [("w", w), ("x", x)] + [
        ("up", z) for z in sorted(up[x], key=lambda z: (length(z), name(z)))
    ]:
        nz = reflected_neighbors(z, up, roots)
        assert set(nz) == set(down(z)) | set(up[z]) and len(nz) == deg[z]
        print(role, name(z), length(z), ("-", "c", "d", "cd")[mask(z)],
              len(nz), len(nz)-length(w), nx.get(z, "-"))
```
