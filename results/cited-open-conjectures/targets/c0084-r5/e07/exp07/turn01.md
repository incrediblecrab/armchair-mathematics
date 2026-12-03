```python
from collections import Counter, deque
from functools import cache

S = "abc"
A = ((2, -1, 0), (-1, 2, -3), (0, -1, 2))
E = (1, 0, 0, 0, 1, 0, 0, 0, 1)

@cache
def step(g, s):
    i = S.index(s)
    return tuple(g[3*r+j] - A[i][j]*g[3*r+i]
                 for r in range(3) for j in range(3))

@cache
def value(word):
    return step(value(word[:-1]), word[-1]) if word else E

def mul(g, h):
    return tuple(g[k]*h[j] + g[k+1]*h[j+3] + g[k+2]*h[j+6]
                 for k in (0, 3, 6) for j in range(3))

# The longest input expression has 25 letters; include its simple neighbors.
red = {E: ""}
queue = deque([E])
while queue:
    g = queue.popleft()
    if len(red[g]) == 26:
        continue
    for s in S:
        h = step(g, s)
        if h not in red:
            red[h] = red[g] + s
            queue.append(h)

def length(g):
    return len(red[g])

def key(g):
    return length(g), red[g]

def maximal(g):
    return all(length(step(g, s)) < length(g) for s in "ac")

def interval(w):
    I = {E}
    for s in red[w]:
        I |= {step(g, s) for g in I}
    return I

def graph(I):
    up = {g: set() for g in I}
    for y in I:
        v = red[y]
        down = {value(v[:i] + v[i+1:]) for i in range(len(v))}
        assert len(down) == len(v) and down <= I
        for x in down:
            assert length(x) < length(y)
            up[x].add(y)
    return up, {g: length(g) + len(up[g]) for g in I}

def embedding(x, y):
    """One-based positions of a reduced subword for x in red[y]."""
    chosen = []
    for i in reversed(range(length(y))):
        h = step(x, red[y][i])
        if length(h) < length(x):
            chosen.append(i+1)
            x = h
    assert x == E
    return chosen[::-1]

@cache
def labels(L):
    # Every edge label is p*s*p^-1 for a prefix p of its upper word.
    return {mul(step(p, s), value(v[::-1]))
            for p, v in red.items() if len(v) < L for s in S}

def certificate(tag, m, x, z, w, I, up, degree):
    L = length(w)
    eligible = sorted((y for y in up[x] if maximal(y)), key=key)

    def direct(g):
        return {h for t in labels(L) if (h := mul(t, g)) in I}

    nx = direct(x)
    assert {y for y in nx if length(y) > length(x)} == up[x]
    for g in {x, z, *eligible}:
        assert len(direct(g)) == degree[g]
    print(tag, "m=", m, "x,z,w=", (red[x], red[z], red[w]),
          "lengths=", (length(x), length(z), L),
          "degrees=", (degree[x], degree[z], degree[w]))
    print("positions x in z, z in w:", embedding(x, z), embedding(z, w))
    print("complete eligible (word,degree):", [(red[y], degree[y]) for y in eligible])
    print("all upward / positive upward / positive eligible:",
          len(up[x]), sum(degree[y] > L for y in up[x]),
          sum(degree[y] > L for y in eligible))

control = value("cbcbca")
Ic = interval(control)
control_degrees = Counter(graph(Ic)[1].values())
assert length(control) == 6 and set(control_degrees) == {6}
print("control degree histogram:", dict(control_degrees))

first = first_failure = False
print("m | w | L | interval | positive vertices | J-max bases | zero J-max bases "
      "| decisive | histogram(# positive eligible : # decisive bases)")
for m in range(1, 7):
    seed = "cba"*m + "cbcb"
    coset = {value(p + seed + q) for p in ("", "b") for q in ("", "a", "c", "ac")}
    w = max(coset, key=length)
    L = length(w)
    I = interval(w)
    assert coset <= I and maximal(w) and sum(length(g) == L for g in coset) == 1
    up, degree = graph(I)
    assert min(degree.values()) >= L and degree[w] == L

    witness = {}
    for g in sorted(I, key=key, reverse=True):
        if degree[g] > L:
            witness[g] = g
        else:
            candidates = [witness[h] for h in up[g]
                          if length(h) == length(g)+1 and h in witness]
            if candidates:
                witness[g] = min(candidates, key=key)

    bases = sorted((g for g in I if maximal(g)), key=key)
    zeros = [g for g in bases if degree[g] == L]
    decisive = [g for g in zeros if g in witness]
    survivors = {g: sum(maximal(h) and degree[h] > L for h in up[g]) for g in decisive}
    print(m, red[w], L, len(I), sum(d > L for d in degree.values()), len(bases),
          len(zeros), len(decisive), dict(sorted(Counter(survivors.values()).items())),
          sep=" | ")
    if decisive and not first:
        x = decisive[0]
        certificate("FIRST DECISIVE", m, x, witness[x], w, I, up, degree)
        first = True
    failures = [g for g in decisive if survivors[g] == 0]
    if failures and not first_failure:
        x = failures[0]
        certificate("COUNTEREXAMPLE", m, x, witness[x], w, I, up, degree)
        first_failure = True
```
