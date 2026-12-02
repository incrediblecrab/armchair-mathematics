```python
from collections import Counter, defaultdict
from functools import cache

# State for w: the three simple-coroot pairings of w^{-1}rho.
# rho has pairings (1,1,1) and trivial stabilizer.
E = (1, 1, 1)
S = range(3)
AC, AB, BC = (0, 2), (0, 1), (1, 2)
Js = (AC, AB)
Ks = (3, 4, 5)

def step(u, i):
    p, q, r = u
    if i == 0:
        return (-p, q + 3*p, r)
    if i == 1:
        return (p + q, -q, r + q)
    return (p, q + 3*r, -r)

def act(u, word):
    for i in word:
        u = step(u, i)
    return u

@cache
def red(u):
    if u == E:
        return ()
    i = next(i for i in S if u[i] < 0)
    return red(step(u, i)) + (i,)

def letters(word):
    return ''.join('abc'[i] for i in word) or 'e'

def name(u):
    return letters(red(u))

def maximal(u, J):
    return all(u[i] < 0 for i in J)

def ball(n):
    layer = {E}
    result = set(layer)
    for _ in range(n):
        layer = {step(u, i) for u in layer for i in S if u[i] > 0}
        result.update(layer)
    return sorted(result, key=lambda u: (len(red(u)), red(u)))

def alternating(P, j, k):
    return tuple(P[(j+t) % 2] for t in range(k))

def below(u, topword):
    # Right-to-left greedy reduced subword test.
    if len(red(u)) > len(topword):
        return False
    for i in reversed(topword):
        if u[i] < 0:
            u = step(u, i)
    return u == E

V = ball(12)
tops = {}
for J, suffix in ((AC, AC), (AB, AB*3)):
    tops[J] = []
    for v in V:
        if all(v[i] > 0 for i in J):
            word = red(v) + suffix
            w = act(v, suffix)
            assert maximal(w, J) and len(red(w)) == len(word)
            tops[J].append((w, word))
    assert len({w for w, _ in tops[J]}) == len(tops[J])

@cache
def topmask(J, y):
    return sum(1 << i for i, (_, rw) in enumerate(tops[J]) if below(y, rw))

def indices(mask):
    while mask:
        bit = mask & -mask
        yield bit.bit_length() - 1
        mask ^= bit

groups = {}
for P in (AB, BC):
    for g in ball(3):
        if not all(g[i] > 0 for i in P):
            continue
        G = red(g)
        generators = frozenset(act(E, G+(i,)+G[::-1]) for i in P)
        if all(len(red(h)) == 1 for h in generators):
            continue
        groups.setdefault(generators, (P, G))

print("tops by J:", {letters(J): len(tops[J]) for J in Js})
print("nonstandard (P,g):", [(letters(P), letters(G)) for P,G in groups.values()])

# Counts distinguish cosets, starts, and occurrences with a top.
cosets = Counter()
cuts = Counter()
raw = Counter()
cutstarts = Counter()
both_k = Counter()
hidden_extensions = Counter()
todo = defaultdict(lambda: defaultdict(list))
examples = {}
minima = ball(5)

def remember(key, score, data):
    if key not in examples or score < examples[key][0]:
        examples[key] = (score, data)

for P, G in groups.values():
    hlevels = [tuple(dict.fromkeys(
        act(E, G + alternating(P, j, k) + G[::-1]) for j in (0, 1)
    )) for k in range(7)]
    assert list(map(len, hlevels)) == [1, 2, 2, 2, 2, 2, 1]
    for x0 in minima:
        levels = [tuple(act(h, red(x0)) for h in hs) for hs in hlevels]
        if any(len(red(u)) <= len(red(x0)) for lev in levels[1:] for u in lev):
            continue
        assert all(max(len(red(u)) for u in levels[i]) <
                   min(len(red(u)) for u in levels[i+1]) for i in range(6))
        cosets[letters(P), letters(G)] += 1
        for J in Js:
            for k in Ks:
                maxima, nextlev, endpoints = levels[k], levels[k+1], levels[k-1]
                common = topmask(J, maxima[0]) & topmask(J, maxima[1])
                extensions = [topmask(J, y) for y in nextlev]
                anyext, allext = 0, common
                for m in extensions:
                    anyext |= m
                    allext &= m
                cut = common & ~anyext
                cuts[J,k] += cut.bit_count()
                both_k[J,k] += common.bit_count()
                hidden = sum(not maximal(y, J) for y in endpoints)
                for x in levels[k-2]:
                    if not maximal(x, J):
                        continue
                    raw[J,k,hidden] += 1
                    cutstarts[J,k,hidden] += cut.bit_count()
                    desc = (letters(P), letters(G), name(x0), k, name(x),
                            tuple(map(name, endpoints)), tuple(map(name, maxima)),
                            tuple(map(name, nextlev)))
                    if cut:
                        iw = next(indices(cut))
                        w = tops[J][iw][0]
                        remember(("cut", J), (-hidden, len(red(w)), len(red(x))),
                                 (name(w), hidden, desc))
                    if hidden != 2:
                        continue
                    remember(("raw hidden", J), (len(red(x)), k), desc)
                    hidden_extensions[J,k,0] += cut.bit_count()
                    if len(nextlev) == 1:
                        hidden_extensions[J,k,1] += allext.bit_count()
                    else:
                        hidden_extensions[J,k,1] += (common & anyext & ~allext).bit_count()
                        hidden_extensions[J,k,2] += allext.bit_count()
                    if common & anyext:
                        iw = next(indices(common & anyext))
                        w, rw = tops[J][iw]
                        remember(("extended hidden", J), (len(rw), k),
                                 (name(w), tuple(name(y) for y in nextlev if below(y, rw)), desc))
                    for iw in indices(cut):
                        todo[J,iw][x].append((P,G,x0,k,endpoints,maxima,nextlev))

print("H-coset minima by (P,g):", sorted(cosets.items()))
print("J k | (H,x0,w) both-k, exact-cut | raw maximal starts by #hidden=0,1,2"
      " | exact-cut starts by #hidden | jointly hidden both-k occurrences by #extensions=0,1,2")
for J in Js:
    for k in Ks:
        print(letters(J), k, both_k[J,k], cuts[J,k],
              [raw[J,k,h] for h in range(3)],
              [cutstarts[J,k,h] for h in range(3)],
              [hidden_extensions[J,k,n] for n in range(3)])
print("screen examples: desc=(P,g,x0,k,x,level k-1,level k,level k+1)")
for (kind,J), (_, data) in examples.items():
    print(kind, letters(J), data)
print("surviving (J,w):", len(todo), "distinct (J,w,x):", sum(map(len, todo.values())))

@cache
def down(y):
    # Delete one letter, not necessarily leaving a reduced expression.
    if y == E:
        return ()
    i = red(y)[-1]
    p = step(y, i)
    ans = (p,) + tuple(step(z, i) for z in down(p))
    assert len(set(ans)) == len(red(y)) and all(len(red(z)) < len(red(y)) for z in ans)
    return ans

outcomes = Counter()
defects = Counter()
certs = {}
for (J, iw), starts in todo.items():
    w, rw = tops[J][iw]
    L = len(rw)
    ideal = {E}
    for i in rw:
        ideal.update([step(u, i) for u in ideal])
    deg = {u: len(red(u)) for u in ideal}
    up = {x: [] for x in starts}
    for y in ideal:
        for u in down(y):
            deg[u] += 1
            if u in up:
                up[u].append(y)
    assert min(deg.values()) == L and deg[w] == L
    for x, contexts in starts.items():
        assert deg[x] == len(red(x)) + len(up[x])
        eligible = sorted((y for y in up[x] if maximal(y, J)), key=lambda y: (len(red(y)), red(y)))
        detectors = [y for y in eligible if deg[y] > L]
        q = deg[x] - L
        category = "positive start" if q else ("rescued" if detectors else "COUNTEREXAMPLE")
        outcomes[letters(J), category] += 1
        defects[letters(J), q] += 1
        for P,G,x0,k,endpoints,maxima,nextlev in contexts:
            assert all(y in up[x] and not maximal(y,J) for y in endpoints)
            assert all(y in ideal for y in maxima) and all(y not in ideal for y in nextlev)
            if not q:
                assert all(deg[y] > L for y in endpoints)
            score = (q, len(detectors), L, len(ideal), name(w), name(x))
            data = dict(J=letters(J), P=letters(P), g=letters(G), x0=name(x0), k=k,
                        w=name(w), x=name(x), L=L, ideal_size=len(ideal), degree_x=deg[x],
                        hidden=[(name(y), len(red(y)), deg[y]) for y in endpoints],
                        maxima=list(map(name,maxima)), excluded=list(map(name,nextlev)),
                        eligible=[(name(y), len(red(y)), deg[y]) for y in eligible])
            key = (category,J,k)
            if key not in certs or score < certs[key][0]:
                certs[key] = (score,data)

print("distinct (J,w,x) outcomes:", sorted(outcomes.items()))
print("start-defect histogram:", sorted(defects.items()))
print("representatives; neighbor entries are (reduced word, ambient length, ambient degree):")
for (category,J,k), (_,data) in sorted(certs.items()):
    print(category, data)
```
