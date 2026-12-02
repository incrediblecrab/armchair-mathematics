```python
from functools import cache
from collections import Counter

E = (1, 1, 1, 1)
S = "abcd"

@cache
def step(p, i):
    a, b, c, d = p
    if i == 0: return (-a, b+a, c+a, d+a)
    if i == 1: return (a+b, -b, c+b, d+b)
    if i == 2: return (a+c, b+c, -c, d)
    return (a+d, b+d, c, -d)

def act(r, p=E):
    for i in r:
        p = step(p, i)
    return p

def read(s):
    return act(map(S.index, s))

@cache
def word(p):
    for i in range(4):
        if p[i] < 0:
            return word(step(p, i)) + (i,)
    assert p == E
    return ()

def name(p):
    return "".join(S[i] for i in word(p)) or "e"

def L(p):
    return len(word(p))

def maximal(p):
    return p[2] < 0 and p[3] < 0

def le(x, v):
    for s in reversed(word(v)):
        if x[s] < 0:
            x = step(x, s)
    return x == E

@cache
def down(p):
    if p == E: return ()
    s = word(p)[-1]
    u = step(p, s)
    return (u,) + tuple(step(z, s) for z in down(u))

@cache
def upper(p):
    B = {step(p, s) for s in range(4) if p[s] > 0}
    for s in range(4):
        if p[s] < 0:
            B.update(step(h, s) for h in upper(step(p, s)) if h[s] > 0)
    return frozenset(B)

def near(p):
    return {u for u in upper(p) if maximal(u)} | {
        u for u in down(p) if maximal(u) and L(u) == L(p)-1}

def degrees(w):
    I = {E}
    for s in word(w):
        I.update(step(p, s) for p in tuple(I) if p[s] > 0)
    D = {p: L(p) for p in I}
    for p in I:
        for u in down(p):
            D[u] += 1
    assert min(D.values()) == L(w)
    return D

W = read("abc"*4 + "d")
X, Y = read("bcacd"), read("cacbcacd")
sources = [(X, Y), (read("cabdc"), read("abacabdc"))]
base = degrees(W)
for x, y in sources:
    assert base[x] == 13 and base[y] == 14
    assert {v for v in base if maximal(v) and base[v] > 13 and x in down(v)} == {y}

B1 = near(W)
B2 = {W} | B1 | {v for h in B1 for v in near(h)}
print("Canonical ball size:", len(B2))
joint, designs = Counter(), []
for w in sorted(B2, key=name):
    D = degrees(w)
    n = L(w)
    for x, y in sources:
        assert x in D
        if D[x] != n:
            continue
        state = "absent" if y not in D else ("neutral" if D[y] == n else "positive")
        pos = [v for v in D if D[v] > n and le(x, v)]
        elig = [v for v in pos if maximal(v) and x in down(v)]
        shortest = min((L(v)-L(x) for v in elig), default=None)
        result = ("regular" if not pos else "FAIL" if not elig else f"jump {shortest}")
        joint[state, result] += 1
        if state != "positive" and pos:
            designs.append((name(w), name(x), state, name(elig[0]) if elig else None))
    if w not in upper(W) or (D[X]-base[X], D[Y]-base[Y]) != (1, 0):
        continue
    # Independent degree check on [X,w]: form actual left reflection labels
    # from inversion roots, then multiply each label into each interval vertex.
    T = set()
    for v in D:
        r = word(v)
        for j, s in enumerate(r):
            h = r[:j]
            T.add(act(h + (s,) + h[::-1]))
    def neighbors(v):
        return {u for t in T if (u := act(word(v), t)) in D}
    interval = [v for v in D if le(X, v)]
    degrees2 = {v: len(neighbors(v)) for v in interval}
    assert all(degrees2[v] == D[v] for v in interval)
    ends = sorted((v for v in neighbors(X) if L(v)>L(X) and maximal(v)),
                  key=lambda v: (L(v), name(v)))
    print("Unique (1,0) upper cover:",
          dict(w=name(w), length=n, ideal=len(D), labels=len(T),
               interval=len(interval), interval_degrees=dict(Counter(degrees2.values())),
               dx=D[X], dy=D[Y],
               added_at_x=sorted(name(v) for v in neighbors(X) if v not in base),
               added_at_y=sorted(name(v) for v in neighbors(Y) if v not in base),
               eligible_at_x=[(name(v), D[v]) for v in ends]))
print("Canonical ball, both original sources, q(x)=0:", sorted(joint.items()))
print("Old witness absent/neutral but positive defect retained above a zero source:", designs)
```
