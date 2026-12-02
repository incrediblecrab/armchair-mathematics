```python
from functools import cache
from collections import Counter

S = "pabq"
E = (1, 1, 1, 1)

# The key for g is the tuple of simple-coroot pairings of g^{-1}rho.
# rho has trivial stabilizer. Negative coordinates are precisely right descents.
@cache
def step(g, i):
    p, a, b, q = g
    if i == 0: return (-p, a+p, b, q)
    if i == 1: return (p+a, -a, b+a, q)
    if i == 2: return (p, a+3*b, -b, q+b)
    return (p, a, b+q, -q)

def mask(g):
    return int(g[1] < 0) + 2*int(g[2] < 0)

def last(g):
    return next(i for i, c in enumerate(g) if c < 0)

@cache
def word(g):
    if g == E: return ""
    i = last(g)
    return word(step(g, i)) + S[i]

@cache
def down(g):
    if g == E: return ()
    i = last(g)
    h = step(g, i)
    # Delete the final letter, or delete one earlier letter and keep the final one.
    d = (h,) + tuple(step(z, i) for z in down(h))
    assert len(set(d)) == len(d)
    return d

def project_max(g):
    while mask(g) != 3:
        g = step(g, 1 if g[1] > 0 else 2)
    return g

def ideal(w):
    I = {E}
    for s in w:
        i = S.index(s)
        I |= {step(g, i) for g in I}
    return I

def product(w):
    g = E
    for s in w:
        g = step(g, S.index(s))
    return g

# Ascending BFS, retaining the first word for each element of each length.
layer = {E: ""}
prefixes = {}
for k in range(1, 12):
    nxt = {}
    for g, u in layer.items():
        for i, s in enumerate(S):
            if g[i] > 0:
                nxt.setdefault(step(g, i), u+s)
    layer = nxt
    if k >= 6:
        prefixes[k] = [u for g, u in layer.items()
                       if mask(g) == 0 and "p" in u and "q" in u]

examples = {}
def test(v, C, patterns):
    w = v + "ababab"
    top = product(w)
    I = ideal(w)
    L = len(w)
    assert len(down(top)) == L and mask(top) == 3
    maxima = {g for g in I if mask(g) == 3}
    assert len(I) == 12*len(maxima)
    deg = {g: len(down(g)) for g in I}
    up = {g: [] for g in maxima}
    for y in I:
        for x in down(y):
            deg[x] += 1
            if x in up:
                up[x].append(y)
    assert min(deg.values()) == deg[top] == L

    # Transitive positivity, independent of the test for an immediate detector.
    witness = {z: z for z in I if deg[z] > L}
    for y in sorted(I, key=lambda g: (-len(down(g)), g)):
        if y in witness:
            for x in down(y):
                witness.setdefault(x, witness[y])

    C["tops"] += 1
    C["pairs"] += len(maxima)
    for x in sorted(maxima, key=lambda g: (len(down(g)), g)):
        if deg[x] != L:
            continue
        C["flat"] += 1
        counts = [0]*4
        for y in up[x]:
            if deg[y] > L:
                counts[mask(y)] += 1
        patterns[tuple(counts)] += 1
        for m, n in enumerate(counts):
            C["edges_"+("none","a","b","ab")[m]] += n
        if x not in witness:
            assert not any(counts)
            continue
        C["critical"] += 1
        both = bool(counts[1] and counts[2])
        C["both_singletons"] += int(both)
        C["no_joint"] += int(not counts[3])
        C["both_no_joint"] += int(both and not counts[3])
        joints = [y for y in up[x] if mask(y) == 3 and deg[y] > L]
        jump = min((len(down(y))-len(down(x)) for y in joints), default=0)
        if jump:
            C["min_joint_jump_"+str(jump)] += 1
        kind = ("counterexample" if not joints else
                "both_singletons_rescued" if both else
                "one_singleton_rescued" if counts[1] or counts[2] else
                "other_critical")
        if kind not in examples:
            def info(g):
                return (word(g), len(down(g)), deg[g], ("none","a","b","ab")[mask(g)])
            pos = sorted((y for y in up[x] if deg[y] > L),
                         key=lambda y: (mask(y) == 3, len(down(y)), word(y)))
            z = pos[0] if pos else witness[x]
            zm = project_max(z)
            assert zm in I and deg[zm] == deg[z]
            examples[kind] = dict(v=v, w=w, ideal_size=len(I), x=info(x),
                                  witness=info(z), witness_max=info(zm),
                                  counts=counts, all_up=sorted(map(info, up[x])))

total, allpatterns = Counter(), Counter()
for k, vs in prefixes.items():
    C, patterns = Counter(), Counter()
    for v in vs[:64]:
        test(v, C, patterns)
    total.update(C)
    allpatterns.update(patterns)
    print("prefix_length", k, "qualifying", len(vs), "results", dict(C), flush=True)
print("TOTAL", dict(total))
print("per-flat histogram (n_empty,n_a,n_b,n_ab): multiplicity",
      sorted(allpatterns.items()))
for kind, ex in examples.items():
    print(kind, ex)
```
