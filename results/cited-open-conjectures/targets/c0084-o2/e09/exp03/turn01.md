```python
from collections import Counter
from functools import cache

# Integral simple-root representation. The off-diagonal products are
# 3 on bc, 1 on ab, and 12 on ac, giving (m_ab,m_bc,m_ac)=(3,6,infinity).
A = ((2, -1, -6), (-1, 2, -3), (-2, -1, 2))
E = (1, 0, 0, 0, 1, 0, 0, 0, 1)
I, K = (0, 1), (1, 2)

@cache
def right(g, i):
    return tuple(g[3*r+c] - g[3*r+i]*A[i][c]
                 for r in range(3) for c in range(3))

@cache
def left(i, g):
    row = tuple(g[3*i+c] - sum(A[i][j]*g[3*j+c] for j in range(3))
                for c in range(3))
    return g[:3*i] + row + g[3*i+3:]

def rdesc(g, i):
    return all(g[j+i] <= 0 for j in (0, 3, 6))

@cache
def word(g):
    if g == E:
        return ()
    i = next(i for i in range(3) if rdesc(g, i))
    return word(right(g, i)) + (i,)

def length(g):
    return len(word(g))

def name(g):
    return ''.join('abc'[i] for i in word(g)) or 'e'

@cache
def value(p):
    return right(value(p[:-1]), p[-1]) if p else E

@cache
def ideal(g):
    if g == E:
        return frozenset((E,))
    i = word(g)[-1]
    prev = ideal(right(g, i))
    return prev.union(right(v, i) for v in prev)

@cache
def down(g):
    p = word(g)
    ds = tuple(value(p[:j] + p[j+1:]) for j in range(len(p)))
    assert len(set(ds)) == len(p) and all(length(v) < len(p) for v in ds)
    return ds

classes, class_of = {}, {}
def maximum(g):
    if g not in class_of:
        seen, stack = {g}, [g]
        while stack:
            v = stack.pop()
            for h in (left(0, v), left(1, v), right(v, 1), right(v, 2)):
                if h not in seen:
                    seen.add(h)
                    stack.append(h)
        m = max(seen, key=length)
        assert sum(length(v) == length(m) for v in seen) == 1
        assert len(seen) <= 72 and seen.isdisjoint(class_of)
        classes[m] = frozenset(seen)
        class_of.update(dict.fromkeys(seen, m))
    return class_of[g]

def mul(g, h):
    return tuple(g[r]*h[c] + g[r+1]*h[c+3] + g[r+2]*h[c+6]
                 for r in (0, 3, 6) for c in range(3))

def independent_neighbors(x, V):
    inv = value(word(x)[::-1])
    assert mul(x, inv) == E
    out = set()
    for v in V:
        if (length(v) - length(x)) % 2:
            t = mul(v, inv)
            if mul(t, t) == E:
                out.add(v)
    return out

tops = {}
layer = {E}
for k in range(9):
    for u in layer:
        assert length(u) == k
        if not any(rdesc(u, i) for i in K) and all(length(left(i, u)) > k for i in I):
            w = maximum(u)
            assert w not in tops and length(w) <= k + 9
            assert {v for v in classes[w] if length(v) <= k} == {u}
            tops[w] = u
    if k < 8:
        layer = {right(u, i) for u in layer for i in range(3) if not rdesc(u, i)}

stats = [Counter() for _ in range(9)]
incidence, marked_vs_hit, top_lengths = Counter(), Counter(), Counter()
failure = example = None

def certificate(x, z, w, u, V, q, up):
    assert x in ideal(z) and z in V and q[z] > 0 and q[x] == 0
    star = independent_neighbors(x, V)
    higher = sorted((v for v in star if length(v) > length(x)), key=lambda v: (length(v), word(v)))
    assert set(higher) == set(up[x])
    for y in {x, z, *higher}:
        assert len(independent_neighbors(y, V)) == length(w) + q[y]
    return dict(u=name(u), w=name(w), L=length(w), interval_size=len(V),
                x=name(x), degree_x=len(star), z=name(z), degree_z=length(w)+q[z],
                upward_star_degrees=[(name(v), length(w)+q[v]) for v in higher])

for w, u in sorted(tops.items(), key=lambda p: (length(p[1]), word(p[1]))):
    L, V = length(w), ideal(w)
    up = {v: [] for v in V}
    for v in V:
        for h in down(v):
            up[h].append(v)
    q = {v: length(v) + len(up[v]) - L for v in V}
    assert min(q.values()) >= 0 and q[w] == 0
    assert sum(q.values()) == sum(2*length(v)-L for v in V)

    maxima = {maximum(v) for v in V}
    for m in maxima:
        assert classes[m] <= V and all(q[v] == q[m] for v in classes[m])
    P = {m for m in maxima if q[m] > 0}

    # Independent comparability check for every individual source, not just
    # double-coset maxima: propagate positive vertices down actual covers.
    below_positive = {v for v in V if q[v] > 0}
    for v in sorted(V, key=length, reverse=True):
        if v in below_positive:
            below_positive.update(h for h in down(v) if length(h)+1 == length(v))
    relevant = {v for v in below_positive if q[v] == 0}
    missed = {v for v in relevant if not any(q[h] > 0 for h in up[v])}

    s = stats[length(u)]
    s.update(tops=1, vertices=len(V), cosets=len(maxima), positive_tops=int(bool(P)),
             positive_cosets=len(P), zero_cosets=len(maxima)-len(P),
             relevant_vertices=len(relevant), missed_vertices=len(missed))
    s['max_defect'] = max(s['max_defect'], max(q.values()))
    top_lengths[L] += 1
    for x in sorted(maxima-P, key=word):
        marked = {m for m in P if x in ideal(m)}
        assert bool(marked) == (x in relevant)
        if not marked:
            continue
        hit = {maximum(v) for v in up[x] if q[v] > 0}
        assert hit <= marked and (not hit) == (x in missed)
        independent = independent_neighbors(x, V)
        assert {v for v in independent if length(v) > length(x)} == set(up[x])
        incidence[len(hit)] += 1
        marked_vs_hit[len(marked), len(hit)] += 1
        s['marked_sources'] += 1
        score = (len(hit), -len(marked), L, word(x), word(w))
        if hit and (example is None or score < example[0]):
            z = min(marked-hit or marked, key=lambda v: (length(v), word(v)))
            example = (score, x, z, w, len(marked), len(hit))
    if missed and failure is None:
        x = min(missed, key=lambda v: (v not in maxima, length(v), word(v)))
        z = min((m for m in P if x in ideal(m)), key=lambda v: (length(v), word(v)))
        failure = certificate(x, z, w, u, V, q, up)

cols = ('tops', 'vertices', 'cosets', 'positive_tops', 'positive_cosets', 'zero_cosets',
        'marked_sources', 'relevant_vertices', 'missed_vertices', 'max_defect')
print('length(u)', *cols)
for k, s in enumerate(stats):
    print(k, *(s[c] for c in cols))
print('top length histogram:', sorted(top_lengths.items()))
print('incident positive double cosets -> number of marked zero sources:', sorted(incidence.items()))
print('(marked, incident) -> number of marked zero sources:', sorted(marked_vs_hit.items()))
print('counterexample (J empty):', failure)
if example is not None:
    _, x, z, w, nm, nh = example
    V = ideal(w)
    up = {v: [] for v in V}
    for v in V:
        for h in down(v):
            up[h].append(v)
    q = {v: length(v)+len(up[v])-length(w) for v in V}
    print('detected example; marked, incident:', nm, nh,
          certificate(x, z, w, tops[w], V, q, up))
```
