```python
from itertools import product, permutations
from functools import cache
from collections import deque, Counter
from time import monotonic

# Rim order (A, x0, B, x1). Seed: rim cycle, diagonal x0-x1,
# and one degree-three guard in each of the two triangular faces.
# Letter (i,g) adds a fresh vertex adjacent to rim vertices i-1,i,i+1
# outside the rim, replacing i on the rim. If g=1, put a degree-three
# guard in each of the two new bounded faces. No old edges are removed.
Q = range(4)
B = (1, 2, 4, 8)
cap = tuple(15 if m.bit_count() >= 3 else m for m in range(16))
perms = list(permutations(Q))
maps = [tuple(sum(B[p[j]] for j in Q if m & B[j]) for m in range(16))
        for p in perms]
rename = {}
for c in product(Q, repeat=4):
    images = [tuple(p[j] for j in c) for p in perms]
    z = min(images)
    rename[c] = z, [maps[i] for i, t in enumerate(images) if t == z]

states, ids = [], {}
@cache
def sid(c, m):
    z, pp = rename[c]
    t = z, min(tuple(p[a] for a in m) for p in pp)
    if t not in ids:
        ids[t] = len(states)
        states.append(t)
    return ids[t]

def members(x):
    while x:
        b = x & -x
        yield b.bit_length() - 1
        x ^= b

def seed(equal):
    out = 0
    for c in product(Q, repeat=4):
        a, u, b, v = map(B.__getitem__, c)
        if (a == b) != equal or (a|u|v).bit_count() != 3 or (b|u|v).bit_count() != 3:
            continue
        for h, j in product(B, repeat=2):
            m = (u|v|h, a|b|v|h|j, u|v|j, a|b|u|h|j)
            out |= 1 << sid(c, tuple(cap[t] for t in m))
    return out

@cache
def transition(s, i, g):
    c, m = states[s]
    l, r = (i-1)%4, (i+1)%4
    a, o, b = B[c[l]], B[c[i]], B[c[r]]
    out = 0
    for x in Q:
        z = B[x]
        if g and ((a|o|z).bit_count() != 3 or (b|o|z).bit_count() != 3):
            continue
        nc = c[:i] + (x,) + c[i+1:]
        for h, j in (product(B, repeat=2) if g else [(0, 0)]):
            if cap[m[i]|z|h|j] != 15:
                continue
            nm = list(m)
            nm[l], nm[r], nm[i] = cap[m[l]|z|h], cap[m[r]|z|j], cap[a|o|b|h|j]
            out |= 1 << sid(nc, tuple(nm))
    return out

# Same rim colors and supersets of seen colors dominate for every
# continuation, since terminal tests and mask updates are monotone.
@cache
def strictly_below(s):
    c, m = states[s]
    choices = []
    for i in Q:
        need = B[c[(i-1)%4]] | B[c[(i+1)%4]]
        choices.append([t for t in range(1,16) if cap[t] == t
                        and (t & need) == need and (t & m[i]) == t])
    out = 0
    for t in product(*choices):
        out |= 1 << sid(c, t)
    return out & ~(1 << s)

@cache
def compress(raw):
    below = 0
    for s in members(raw):
        below |= strictly_below(s)
    return raw & ~below, raw | below

@cache
def move(X, i, g):
    y = 0
    for s in members(X):
        y |= transition(s, i, g)
    return compress(y)[0]

@cache
def accepted(X):
    return sum(states[s][1] == (15,)*4 for s in members(X))

def summary(X):
    return X.bit_count(), accepted(X)

# Exact fixed-pole prefix dynamics, retaining both initial pole cases.
D, E = (compress(seed(eq))[0] for eq in (False, True))
d, e = D, E
prefix, first = [], {}
for m in range(1,65):
    if (d,e) in first:
        print("prefix repeat m, first m:", m, first[d,e])
        break
    first[d,e] = m
    prefix.append((d,e))
    print("path edges", m, "distinct/equal (maximal orbits, accepting orbits):",
          summary(d), summary(e), "unguarded finish at rim slots 0..3:",
          [(accepted(move(d,i,0)), accepted(move(e,i,0))) for i in Q])
    d, e = move(d,3,1), move(e,3,1)

# Search all suffix words rather than setting a bound on the repeat k.
# If an earlier subset X is dominated by a new Y up to rim symmetry,
# any rejecting continuation from Y induces one from X.
dihedral = [tuple((a+j*b)%4 for j in Q) for a in Q for b in (1,-1)]
@cache
def orbit(X):
    ans = []
    for p in dihedral:
        y = 0
        for s in members(X):
            c, m = states[s]
            y |= 1 << sid(tuple(c[i] for i in p), tuple(m[i] for i in p))
        ans.append(y)
    return tuple(sorted(set(ans)))

def search():
    start = monotonic()
    work, basis, layers = deque(), [], Counter()
    ntests = nprune = 0
    # m=1 alone already includes every longer prefix as a word. Seeding
    # other prefix phases explicitly permits reporting the relevant parity.
    seen_exact = set()
    def admit(X, m, w):
        nonlocal nprune
        if X in seen_exact:
            nprune += 1
            return
        seen_exact.add(X)
        cover = compress(X)[1]
        if any((v & cover) == v for row in basis for v in row):
            nprune += 1
            return
        basis.append(orbit(X))
        work.append((X,m,w))
    for m,(d,e) in enumerate(prefix,1):
        admit(compress(d|e)[0], m, ())
    while work:
        X,m,w = work.popleft()
        layers[len(w)] += 1
        for i,g in product(Q,(0,1)):
            Y = move(X,i,g)
            ntests += 1
            if not accepted(Y):
                word = w+((i,g),)
                print("ZERO: seed, m, suffix:", m, word)
                d,e = prefix[m-1]
                for a,b in word:
                    d,e = move(d,a,b),move(e,a,b)
                    print("after", (a,b), "distinct/equal:", summary(d), summary(e))
                return
            admit(Y,m,w+((i,g),))
        if monotonic()-start > 150 or len(basis) > 4000:
            print("BOUNDED search; pending:", len(work))
            break
    else:
        print("CLOSED: every finite guarded/unguarded word accepts.")
    print("basis size, transitions tested, pruned:",len(basis),ntests,nprune)
    print("expanded by suffix depth:",sorted(layers.items()))

search()
```
