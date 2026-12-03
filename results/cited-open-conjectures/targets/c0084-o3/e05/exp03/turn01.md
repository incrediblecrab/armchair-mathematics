```python
from collections import Counter
from functools import cache

# Row-major matrices in the simple-root basis, with Cartan rows
# (2,-2,-2), (-1,2,-1), (-1,-1,2). All entries are Python integers.
def right(M, s):
    u,v,z, U,V,Z, p,q,r = M
    if s == 0:
        return (-u,v+2*u,z+2*u, -U,V+2*U,Z+2*U, -p,q+2*p,r+2*p)
    if s == 1:
        return (u+v,-v,z+v, U+V,-V,Z+V, p+q,-q,r+q)
    return (u+z,v+z,-z, U+Z,V+Z,-Z, p+r,q+r,-r)

I = (1,0,0,0,1,0,0,0,1)
mats, words, step, idx = [I], [b''], [[-1]*3], {I:0}
for y, word in enumerate(words):
    if len(word) == 18:
        break
    for s in range(3):
        if step[y][s] >= 0:
            continue
        M = right(mats[y], s)
        z = idx.get(M)
        if z is None:
            z = len(words)
            idx[M] = z
            mats.append(M)
            words.append(word + bytes([s]))
            step.append([-1]*3)
        step[y][s] = z
        step[z][s] = y

L = list(map(len, words))
def move(y, s):
    z = step[y][s]
    assert z >= 0, (y,s)
    return z

def walk(word):
    y = 0
    for s in word:
        y = move(y,s)
    return y

def fmt(word):
    return ''.join('abc'[s] for s in word) or 'e'

def name(y):
    return fmt(words[y])

@cache
def inv(y):
    return walk(reversed(words[y]))

def rmax(y):
    return max((y,move(y,0)), key=L.__getitem__)

@cache
def dmax(y):
    left = inv(move(inv(y),0))
    D = {y,left,move(y,0),move(left,0)}
    m = max(D, key=L.__getitem__)
    assert sum(L[u] == L[m] for u in D) == 1
    return m

@cache
def down(y):
    if y == 0:
        return ()
    s = words[y][-1]
    p = move(y,s)
    # Delete the last letter, or delete an earlier letter and keep s.
    D = (p,) + tuple(move(u,s) for u in down(p))
    assert len(set(D)) == L[y] and all(L[u] < L[y] for u in D)
    return D

def interval(w):
    B = {0}
    for s in words[w]:
        B.update({move(y,s) for y in B})
    return B

a = walk([0])
gs = [y for y in range(len(words)) if L[y] <= 6]
hs = [bytes(h) for h in [(0,), (1,), (2,), (0,1,0,1), (0,2,0,2)]]
tops = {}
for g in gs:
    v = words[g]
    for h in hs:
        w = dmax(walk(v+h+v[::-1]))
        assert inv(w) == w and L[move(w,0)] < L[w]
        tops.setdefault(w,(fmt(v),fmt(h)))

tab, lengths, base_defects, pair_hist = Counter(), Counter(), Counter(), Counter()
samples = {}
for w in sorted(tops, key=lambda u:(L[u],words[u])):
    n = L[w]
    B = interval(w)
    deg = {y:L[y] for y in B}
    actual, reflections = set(), set()
    for y in B:
        D = down(y)
        for z in D:
            deg[z] += 1
        if a in D:
            actual.add(y)
        if 0 in D:
            reflections.add(y)

    star = {rmax(y) for y in actual}
    assert actual == {move(t,0) for t in reflections if t != a}
    assert star == {rmax(t) for t in reflections if t != a}
    assert len(star) == len(actual) == deg[a]-1 and a not in star
    assert all(deg[y] == deg[dmax(y)] == deg[inv(y)] for y in B)
    assert deg[a] == deg[0] == len(reflections)
    assert min(deg.values()) == deg[w] == n

    positive = {dmax(y) for y in B if deg[y] > n}
    assert all(0 in words[m] and L[move(m,0)] < L[m] for m in positive)
    pairs = sorted((m,inv(m)) for m in positive if m < inv(m))
    hot = {y for y in star if deg[y] > n}
    ranks = Counter(L[y] for y in B)
    pal = all(ranks[k] == ranks[n-k] for k in range(n+1))
    assert pal == (not positive)

    zero = deg[a] == n
    key = (zero, bool(positive), bool(pairs), bool(hot))
    tab[key] += 1
    lengths[n] += 1
    base_defects[deg[a]-n] += 1
    if zero:
        pair_hist[len(pairs)] += 1

    tag = ('WITNESS' if zero and positive and not hot else
           'zero+inverse-pair+detector' if zero and pairs else
           'zero+positive+detector' if zero and positive else
           'excluded-positive-base+inverse-pair' if pairs else None)
    if tag and tag not in samples:
        z = pairs[0][0] if pairs else min(positive)
        samples[tag] = dict(
            g_h=tops[w], w=name(w), length=n, interval_size=len(B),
            rank_counts=[ranks[k] for k in range(n+1)], degree_a=deg[a],
            positive_class_max=name(z), inverse_class_max=name(inv(z)),
            positive_degree=deg[z], inverse_pairs=len(pairs),
            projected_star=[(name(y),deg[y]) for y in sorted(star)],
        )

print("g by length:", sorted(Counter(L[g] for g in gs).items()))
print("raw parameters:", len(gs)*len(hs), "distinct tops:", len(tops))
print("tops by length:", sorted(lengths.items()))
print("tops by base defect:", sorted(base_defects.items()))
print("counts (zero base, positive somewhere, distinct positive inverse pair, positive projected neighbor):")
for k,v in sorted(tab.items()):
    print(k,v)
print("zero-base tops by number of positive inverse pairs:",sorted(pair_hist.items()))
for tag, data in samples.items():
    print(tag, data)
```
