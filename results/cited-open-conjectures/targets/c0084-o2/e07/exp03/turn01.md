```python
from collections import Counter
from functools import cache

# Simple-root representation; matrices are row-major and act on columns.
A = ((2, -1, 0), (-3, 2, -3), (0, -1, 2))
E = (1, 0, 0, 0, 1, 0, 0, 0, 1)

@cache
def step(m, s):
    return tuple(m[3*i+j] - m[3*i+s]*A[s][j]
                 for i in range(3) for j in range(3))

def ascent(m, s):
    return all(m[i+s] >= 0 for i in (0, 3, 6))

@cache
def value(word):
    return step(value(word[:-1]), word[-1]) if word else E

def name(word):
    return ''.join('abc'[s] for s in word) or 'e'

def reduced(word):
    m = E
    for s in word:
        if not ascent(m, s):
            return False
        m = step(m, s)
    return True

@cache
def down(m):
    if m == E:
        return ()
    s = next(s for s in range(3) if not ascent(m, s))
    p = step(m, s)
    # Delete the last letter of p*s, or delete a letter of p and retain s.
    return (p,) + tuple(step(y, s) for y in down(p))

def ideal(word):
    masks = {E: 0}
    for i, s in enumerate(word):
        for v, mask in tuple(masks.items()):
            if ascent(v, s):
                masks.setdefault(step(v, s), mask | (1 << i))
    return masks

front = {E: ()}
us = list(front.values())
for k in range(1, 7):
    nxt = {}
    for v, word in front.items():
        for s in range(3):
            if ascent(v, s):
                nxt.setdefault(step(v, s), word + (s,))
    front = nxt
    us.extend(front.values())

cores = ((1,), (0, 2), (0, 1)*3)
tops = {}
for h in cores:
    for u in us:
        w = u + h + u[::-1]
        if len(set(w)) == 3 and reduced(w):
            v = value(w)
            assert v == value(w[::-1])
            tops.setdefault(v, (h, u, w))

stats = {h: Counter() for h in cores}
source_defects = {h: Counter() for h in cores}
near = {}
print("Conjugators by length:", sorted(Counter(map(len, us)).items()))
print("Retained rows: core u w |I| M number_of_positive_reflections first_detector:degree")
for top, (h, u, w) in sorted(tops.items(), key=lambda item: (len(item[1][2]), item[1][2])):
    S = stats[h]
    S['full-support distinct reduced tops'] += 1
    V = ideal(w)
    L = len(w)
    ell = {v: mask.bit_count() for v, mask in V.items()}
    ranks = Counter(ell.values())
    M = sum((2*k-L)*n for k, n in ranks.items())
    assert ell[top] == L and M >= 0
    assert (M == 0) == all(ranks[k] == ranks[L-k] for k in range(L+1))
    if M == 0:
        S['M=0'] += 1
        continue
    refl = [v for v in V if ell[v] % 2 and E in down(v)]
    qe = len(refl) - L
    assert qe >= 0
    source_defects[h][qe] += 1
    if qe:
        S['M>0, positive source'] += 1
        key = (qe, L, w)
        if h not in near or key < near[h][0]:
            near[h] = (key, name(u), name(w), len(V), M, len(refl))
        continue
    S['retained'] += 1
    up = Counter()
    for v in V:
        D = down(v)
        assert len(set(D)) == len(D) == ell[v]
        assert all(y in V and ell[y] < ell[v] for y in D)
        up.update(D)
    d = {v: ell[v] + up[v] for v in V}
    assert d[E] == L and min(d.values()) == L and sum(d.values())-L*len(V) == M
    def spelling(v):
        return tuple(s for i, s in enumerate(w) if V[v] >> i & 1)
    refl.sort(key=lambda v: (ell[v], spelling(v)))
    pos = [t for t in refl if d[t] > L]
    print(name(h), name(u), name(w), len(V), M, len(pos),
          (name(spelling(pos[0])), d[pos[0]]) if pos else '-')
    if not pos:
        S['counterexamples'] += 1
        z = min((v for v in V if d[v] > L), key=lambda v: (ell[v], spelling(v)))
        print("WITNESS x=e, w=", name(w), "z=", name(spelling(z)),
              "z positions (1-based)=", [i+1 for i in range(L) if V[z] >> i & 1],
              "z degree/up=", (d[z], up[z]), "e degree=", d[E])
        print("Complete reflection star (reduced word, degree, upward count):",
              [(name(spelling(t)), d[t], up[t]) for t in refl])

for h in cores:
    print("Core", name(h), dict(stats[h]), "q(e) histogram for M>0:",
          sorted(source_defects[h].items()))
    if h in near:
        print("Closest positive-source example (u,w,|I|,M,d(e)):", near[h][1:])
print("Distinct tops:", len(tops))
```
