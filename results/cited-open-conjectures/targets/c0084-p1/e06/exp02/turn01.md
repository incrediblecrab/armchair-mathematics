```python
from collections import Counter
from functools import cache
from itertools import product

# An element g is identified by v = 6*g(1/3,1/6).
# Right generators 0,1,2 have walls u1=1/2, u1=u2, u2=0.
E = (2, 1)
offsets = {}
orientations = []
for swap, a, b in product(range(2), (1, -1), (1, -1)):
    def P(x, y):
        return (a*y, b*x) if swap else (a*x, b*y)
    p = P(*E)
    orientations.append(p)
    offsets[p[0] % 6, p[1] % 6] = tuple(
        (x-p[0], y-p[1]) for x, y in (P(4, 1), P(1, 2), P(2, -1))
    )
assert len(offsets) == 8

@cache
def right(v, i):
    x, y = v
    dx, dy = offsets[x % 6, y % 6][i]
    return x+dx, y+dy

def forms(v):
    x, y = v
    return 2*x, 2*y, x+y, x-y

@cache
def length(v):
    # All four normalized forms have floor zero in the fundamental alcove.
    return sum(abs(h // 6) for h in forms(v))

@cache
def desc(v):
    return tuple(i for i in range(3) if length(right(v, i)) < length(v))

@cache
def maximal(v):
    return 0 in desc(v) and 2 in desc(v)

@cache
def coset_top(v):
    c = (v, right(v, 0), right(v, 2), right(right(v, 0), 2))
    t = max(c, key=length)
    assert maximal(t) and sum(maximal(u) for u in c) == 1
    return t

@cache
def word(v):
    if v == E:
        return ()
    i = desc(v)[0]
    return word(right(v, i)) + (i,)

@cache
def ideal(v):
    if v == E:
        return frozenset((E,))
    i = word(v)[-1]
    A = ideal(right(v, i))
    return A.union(right(u, i) for u in A)

def evaluate(s):
    v = E
    for i in s:
        v = right(v, i)
    return v

@cache
def deleted(v):
    s = word(v)
    endpoints = frozenset(evaluate(s[:j] + s[j+1:]) for j in range(len(s)))
    assert len(endpoints) == len(s) == length(v)
    return endpoints

def reflect(v, f, k):
    x, y = v
    m = 6*k
    if f == 0: return m-x, y
    if f == 1: return x, m-y
    if f == 2: return m-y, m-x
    return y+m, x-m

def embedding(v, top):
    # Positions, numbered from one, in the printed reduced word for top.
    used = []
    s = word(top)
    for j in reversed(range(len(s))):
        if s[j] in desc(v):
            used.append(j+1)
            v = right(v, s[j])
    assert v == E
    return used[::-1]

tops = {coset_top((6*i+x, 6*j+y))
        for i, j in product(range(-4, 5), repeat=2) for x, y in orientations}
assert len(tops) == 180
print("distinct tops:", len(tops), "length range:", (min(map(length,tops)), max(map(length,tops))))
stats, diagonal, witness_counts = Counter(), Counter(), Counter()
samples = {}
names = ("2u1", "2u2", "u1+u2", "u1-u2")

for w in sorted(tops, key=lambda v: (length(v), v)):
    L, I = length(w), ideal(w)
    levels = list(zip(*(forms(v) for v in I)))
    walls = [(f, k) for f, hs in enumerate(levels)
             for k in range(-((-min(hs))//6), max(hs)//6 + 1)]
    graph = {v: [(f, k, y) for f, k in walls if (y := reflect(v, f, k)) in I] for v in I}
    deg = {v: len(edges) for v, edges in graph.items()}
    fd = {v: tuple(Counter(f for f,k,y in edges)[i] for i in range(4))
          for v, edges in graph.items()}
    for v, edges in graph.items():
        assert {y for f,k,y in edges if length(y) < length(v)} == deleted(v)
        assert len({y for f,k,y in edges}) == deg[v] >= L
        assert deg[right(v,0)] == deg[right(v,2)] == deg[v]

    positive = {v for v in I if deg[v] > L}
    # Independent of the one-edge test: subword ideals of ALL positive vertices.
    below_positive = set()
    for z in positive:
        below_positive.update(ideal(z))
    stats["tops containing positivity"] += bool(positive)

    for x in sorted(filter(maximal, I), key=lambda v: (length(v), v)):
        stats["comparable maximal pairs"] += 1
        up = [(f,k,y) for f,k,y in graph[x] if length(y) > length(x)]
        eligible = [(f,k,y) for f,k,y in up if maximal(y)]
        good = [(f,k,y) for f,k,y in eligible if y in positive]
        lost = [(f,k,y) for f,k,y in up if f >= 2 and not maximal(y) and y in positive]
        increasing_lost = []
        for f,k,y in up:
            if f < 2 or deg[y] <= deg[x]:
                continue
            diagonal[("zero" if deg[x] == L else "positive",
                      "retains J" if maximal(y) else "loses J",
                      deg[y]-deg[x], fd[y][f]-fd[x][f])] += 1
            if not maximal(y):
                increasing_lost.append((f,k,y))

        zero = deg[x] == L
        need = zero and x in below_positive
        if zero:
            stats["zero-defect pairs"] += 1
            stats["zero pairs with positivity somewhere in I_w"] += bool(positive)
        if need:
            stats["zero pairs with positivity above x"] += 1
            stats["such pairs with a lost positive diagonal"] += bool(lost)
            stats["such pairs with an eligible positive cover"] += any(
                length(y) == length(x)+1 for f,k,y in good)
            stats["such pairs with no eligible positive neighbor"] += not good
            witness_counts[len(good)] += 1

        categories = []
        if need and not good: categories.append("counterexample")
        if need and lost: categories.append("zero source with lost positive diagonal")
        if need and not lost: categories.append("zero source needing a witness, no lost positive diagonal")
        if not zero and increasing_lost: categories.append("positive source with increasing lost diagonal")
        for cat in categories:
            key = (L, len(good), len(eligible), length(x), w, x)
            if cat in samples and samples[cat][0] <= key:
                continue
            choices = increasing_lost or lost or good
            if choices:
                _, _, z = min(choices, key=lambda row: (length(row[2]), row))
            else:
                z = min((z for z in positive if x in ideal(z)), key=lambda z: (length(z), z))
            def detail(v):
                return ("".join(map(str,word(v))), v, length(v), deg[v], fd[v], desc(v))
            def rows(edges):
                return [(names[f], k, detail(y)) for f,k,y in edges]
            samples[cat] = (key, {
                "w": detail(w), "ideal size": len(I), "x": detail(x), "z": detail(z),
                "x in z positions": embedding(x, z), "z in w positions": embedding(z, w),
                "max(z W_J)": detail(coset_top(z)),
                "all eligible upward endpoints": rows(eligible),
                "lost increasing diagonals": rows(increasing_lost),
            })

print("pair counts:", dict(stats))
print("number of eligible positive neighbors -> pairs needing a witness:", sorted(witness_counts.items()))
print("increasing diagonal edges (source, maximality, full increase, parallel-family increase):",
      sorted(diagonal.items()))
print("detail = (reduced word, scaled alcove point, length, full degree, four family degrees, right descents)")
for cat, (_, sample) in samples.items():
    print(cat, sample)
```
