```python
from functools import cache
from collections import Counter

# Cartan matrix, in order a,b,c,d:
# ( 2, 0,-1,-1)
# ( 0, 2,-2,-1)
# (-1,-1, 2,-2)
# (-2,-1,-4, 2)
# Encode u by the simple-coroot pairings of u^{-1} rho, where rho
# has all four pairings 1. Its stabilizer is trivial. Negative entry
# i means precisely that i is a right descent of u.
S = "abcd"
E = (1, 1, 1, 1)

@cache
def step(u, s):
    A, B, C, D = u
    if s == "a": return -A, B, C+A, D+2*A
    if s == "b": return A, -B, C+B, D+B
    if s == "c": return A+C, B+2*C, -C, D+4*C
    if s == "d": return A+D, B+D, C+2*D, -D
    raise ValueError(s)

def act(word, u=E):
    for s in word:
        u = step(u, s)
    return u

@cache
def red(u):
    if u == E:
        return ""
    s = next(s for i, s in enumerate(S) if u[i] < 0)
    return red(step(u, s)) + s

def key(u):
    r = red(u)
    return len(r), r

def maxlift(u):
    for i, s in enumerate("ab"):
        if u[i] > 0:
            u = step(u, s)
    assert u[0] < 0 and u[1] < 0
    return u

@cache
def down(u):
    # For a reduced word ps, deleting the last letter gives p;
    # all other deletions are single deletions of p followed by s.
    if u == E:
        return ()
    s = red(u)[-1]
    p = step(u, s)
    ds = (p,) + tuple(step(v, s) for v in down(p))
    assert len(set(ds)) == len(ds) == len(red(u))
    return ds

def graph(w):
    I = {E}
    for s in red(w):
        I |= {step(u, s) for u in I}
    ordered = sorted(I, key=key)
    up = {u: [] for u in I}
    for y in ordered:
        for x in down(y):
            assert len(red(x)) < len(red(y))
            up[x].append(y)
    d = {u: len(down(u)) + len(up[u]) for u in I}
    L = len(red(w))
    assert min(d.values()) == d[w] == L
    # Propagate witnesses through covers only, independently of whether
    # any single reflection leads from the bottom to a positive vertex.
    wit = {}
    for u in reversed(ordered):
        if d[u] > L:
            wit[u] = u
        else:
            for v in up[u]:
                if len(red(v)) == len(red(u))+1 and v in wit:
                    wit[u] = wit[v]
                    break
    return ordered, up, d, wit

def loss(u):
    return "".join(s for i, s in enumerate("ab") if u[i] > 0)

def describe_neighbor(x, y, d):
    t = act(red(y) + red(x)[::-1])
    assert act(red(t) + red(x)) == y and act(red(t)*2) == E
    return (red(y), red(t), d[y], loss(y) or "-")

p = {}
for i in "cd":
    w0 = E
    while True:
        s = next((s for s in "ab"+i if w0[S.index(s)] > 0), None)
        if s is None:
            break
        w0 = step(w0, s)
    assert len(red(w0)) == 9
    top = act(i + red(w0))
    p[i] = red(act("ab", top))
    ordered, up, d, wit = graph(top)
    x, y = act("ab"), act(i+"ab")
    print("control", i, "w0", red(w0), "top", red(top), "p", p[i],
          "|I|", len(ordered), "L", len(red(top)), "d(ab),d(iab)", (d[x], d[y]))
    assert (len(ordered), len(red(top)), d[x], d[y]) == (44, 8, 8, 9)
    assert y in up[x] and loss(y) == ""

print("h v top L |I| maximal zero need fail | positive upward incidences by lost descents (-,a,b,ab)")
totals, detectors, patterns, distinct = Counter(), Counter(), Counter(), set()
best = None
for h in ("", "a", "b", "ab"):
    for v in ("", "c", "ac", "bc"):
        w = maxlift(act(p["c"] + h + p["d"] + v))
        distinct.add(w)
        L = len(red(w))
        ordered, up, d, wit = graph(w)
        mx = [x for x in ordered if not loss(x)]
        zero = [x for x in mx if d[x] == L]
        need = [x for x in zero if x in wit]
        inc = Counter()
        fails = 0
        for x in need:
            pos = [y for y in up[x] if d[y] > L]
            c = Counter(loss(y) for y in pos)
            inc.update(c)
            counts = tuple(c[k] for k in ("", "a", "b", "ab"))
            patterns[counts] += 1
            detectors[c[""]] += 1
            if c[""] == 0:
                fails += 1
            literal = [y for y in up[x] if not loss(y)]
            score = (c[""] == 0, c["a"] > 0 and c["b"] > 0,
                     bool(len(pos)-c[""]), c[""] == 1, -len(literal), -L)
            if c[""] == 0 or best is None or score > best[0]:
                z = wit[x]
                record = {
                    "h,v": (h or "e", v or "e"), "w": red(w), "L": L,
                    "x,d": (red(x), d[x]), "z,d": (red(z), d[z]),
                    "all maximal up (y,left label,d,lost)": [
                        describe_neighbor(x,y,d) for y in literal],
                    "positive nonmaximal up (y,left label,d,lost)": [
                        describe_neighbor(x,y,d) for y in pos if loss(y)]
                }
                if c[""] == 0:
                    print("COUNTEREXAMPLE", record, flush=True)
                if best is None or score > best[0]:
                    best = score, record
        totals.update(dict(ideal=len(ordered), maximal=len(mx), zero=len(zero),
                           need=len(need), fail=fails))
        print(h or "e", v or "e", red(w), L, len(ordered), len(mx), len(zero),
              len(need), fails, tuple(inc[k] for k in ("", "a", "b", "ab")), flush=True)

print("distinct tops", len(distinct), "parameter-weighted totals", dict(totals))
print("detector multiplicities (number of detectors: bottoms)", dict(sorted(detectors.items())))
print("loss patterns ((retains both,loses a,loses b,loses both): bottoms)",
      sorted(patterns.items()))
print("representative", None if best is None else best[1])
```
