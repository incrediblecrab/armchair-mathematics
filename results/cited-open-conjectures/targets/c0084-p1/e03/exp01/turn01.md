```python
from functools import cache
from itertools import product
from collections import Counter, defaultdict

# Coordinates are the simple-coroot pairings of v^{-1}rho.  rho is regular
# dominant, so its orbit distinguishes group elements and p[i]<0 iff vi<v.
E = (1, 1, 1, 1)
letters = "abcd"

@cache
def step(p, i):
    a, b, c, d = p
    if i == 0: return (-a, b+a, c+a, d+a)
    if i == 1: return (a+b, -b, c+b, d+b)
    if i == 2: return (a+c, b+c, -c, d)
    return (a+d, b+d, c, -d)

def act(seq, p=E):
    for i in seq:
        p = step(p, i)
    return p

def read(s):
    return act(map(letters.index, s))

@cache
def word(p):
    for i, n in enumerate(p):
        if n < 0:
            return word(step(p, i)) + (i,)
    assert p == E
    return ()

@cache
def length(p):
    return len(word(p))

def show(p):
    return "".join(letters[i] for i in word(p)) or "e"

def maximal(p):
    return p[2] < 0 and p[3] < 0

def maximize(p):
    for i in (2, 3):
        if p[i] > 0:
            p = step(p, i)
    return p

@cache
def down(p):
    # All one-letter deletion products, including nonreduced ones.
    if p == E:
        return ()
    s = word(p)[-1]
    u = step(p, s)
    return (u,) + tuple(step(v, s) for v in down(u))

@cache
def upper_covers(p):
    # An insertion can be last. Otherwise a reduced word for p and one
    # for its upper cover have the same last letter. Try EVERY such ending.
    out = {step(p, i) for i in range(4) if p[i] > 0}
    for i in range(4):
        if p[i] < 0:
            out.update(step(h, i) for h in upper_covers(step(p, i)) if h[i] > 0)
    return frozenset(out)

@cache
def covers(p):
    return upper_covers(p) | {u for u in down(p) if length(u)+1 == length(p)}

def ideal(p):
    I = {E}
    for i in word(p):
        I.update([step(v, i) for v in I if v[i] > 0])
    return I

def analyze(w):
    I = ideal(w)
    L = length(w)
    degree = {v: length(v) for v in I}
    witness, jump = {}, {}
    for v in sorted(I, key=length, reverse=True):
        positive = degree[v] > L
        assert degree[v] >= L
        if positive:
            witness[v] = v
        z = witness.get(v)
        emit = positive and maximal(v)
        for u in down(v):
            degree[u] += 1
            if z is not None:
                witness[u] = z
            if emit and maximal(u):
                k = length(v)-length(u)
                if k < jump.get(u, 1000):
                    jump[u] = k
    return degree, witness, jump

def status(w, x, D, Z, K):
    if x not in D: return "absent"
    if D[x] > length(w): return "positive at x"
    if x not in Z: return "regular above x"
    if x not in K: return "FAIL"
    return "jump " + str(K[x])

def certificate(w, x, z, D):
    # Recompute degrees by actual left multiplication, independently of
    # accumulating deletion-edge counts. Every edge label occurs among
    # the prefix-conjugated letters of its higher endpoint.
    I = ideal(w)
    labels = set()
    for v in I:
        r = word(v)
        for j, s in enumerate(r):
            h = r[:j]
            labels.add(act(h + (s,) + h[::-1]))
    def neighbors(v):
        return {u for t in labels if (u := act(word(v), t)) in I}
    assert x in ideal(z) and z in I and maximal(x) and maximal(w)
    ends = sorted((u for u in neighbors(x) if length(u)>length(x) and maximal(u)),
                  key=lambda u: (length(u), show(u)))
    for u in {x, z, *ends}:
        assert len(neighbors(u)) == D[u]
    return dict(w=show(w), x=show(x), z=show(z), lengths=(length(w),length(x),length(z)),
                ideal_size=len(I), reflection_labels=len(labels), dx=D[x], dz=D[z],
                eligible=[(show(u), D[u]) for u in ends])

blocks = ("abc", "bac", "abd", "bad")
old = set()
for n in (3, 4):
    for bs in product(blocks, repeat=n):
        s = "".join(bs)
        if "c" in s and "d" in s:
            old.add(maximize(read(s)))

seeds = defaultdict(list)
baseline_pairs = 0
for w in old:
    D, Z, K = analyze(w)
    for x in D:
        if maximal(x):
            baseline_pairs += 1
            if D[x] == length(w) and x in Z and K.get(x, 0) > 1:
                ys = tuple(v for v in D if maximal(v) and D[v]>length(w) and x in down(v))
                seeds[w].append((x, ys))
print("Recovery: tops, maximal pairs, near-miss pairs:",
      len(old), baseline_pairs, sum(map(len, seeds.values())), flush=True)
print("Seeds (top, sources, old positive eligible endpoints):",
      sorted((show(w), [(show(x), list(map(show, ys))) for x, ys in entries])
             for w, entries in seeds.items()), flush=True)

W = read("abc"*4 + "d")
X = read("bcacd")
Y = read("cacbcacd")
assert any(x == X and Y in ys for x, ys in seeds.get(W, ()))
assert sum(map(len, seeds.values())) == 8

def ball(w, restrict):
    seen = {w}
    front = {w}
    for _ in range(2):
        front = {v for u in front for v in covers(u) if not restrict or maximal(v)} - seen
        seen.update(front)
    return {v for v in seen if maximal(v)}

inside = {w: ball(w, True) for w in seeds}
ambient = {w: ball(w, False) for w in seeds}
native = set.union(*inside.values())
tops = set.union(*ambient.values())
print("Distinct maximal tops: paths inside M, paths in W:", len(native), len(tops),
      "lengths in W-ball:", sorted(Counter(map(length, tops)).items()), flush=True)

total = defaultdict(Counter)
orig = defaultdict(Counter)
upper_A, same_length = Counter(), Counter()
failure_count = 0
examples = {}
for w in sorted(tops, key=lambda u: (length(u), show(u))):
    D, Z, K = analyze(w)
    L = length(w)
    # First test original sources attached to every seed whose ball contains w.
    for seed, pairs in seeds.items():
        if w not in ambient[seed]:
            continue
        for x, ys in pairs:
            s = status(w, x, D, Z, K)
            orig["ambient"][s] += 1
            if w in inside[seed]:
                orig["inside"][s] += 1
            if seed == W and x == X:
                if w in upper_covers(W):
                    upper_A[D[X]-13, D[Y]-14] += 1
                if L == 13 and w != W and w in inside[W]:
                    ystate = ("absent" if Y not in D else
                              "neutral" if D[Y] == L else "positive")
                    same_length[ystate, s] += 1
                    if ystate != "positive" and s.startswith("jump") and (ystate,s) not in examples:
                        u = next(v for v in D if maximal(v) and D[v]>L and X in down(v)
                                 and length(v)-length(X)==K[X])
                        examples[ystate,s] = (show(w), show(u), D[X], D[u])
    # Then test every comparable maximal source; count each (x,w) once.
    for x in D:
        if not maximal(x):
            continue
        s = status(w, x, D, Z, K)
        total["ambient"][s] += 1
        if w in native:
            total["inside"][s] += 1
        if s == "FAIL":
            failure_count += 1
            print("COUNTEREXAMPLE:", certificate(w, x, Z[x], D), flush=True)

print("All maximal pairs by status:", {k:dict(v) for k,v in total.items()})
print("Original (seed,source,new top) triples by status:", {k:dict(v) for k,v in orig.items()})
print("Canonical upper covers in M: (A(x),A(y)) multiplicities:", sorted(upper_A.items()))
print("Canonical same-length replacements inside M: (old y state, x result):", sorted(same_length.items()))
print("Examples with replacement witness (new top, eligible endpoint, degrees):", examples)
print("Distinct failed pairs:", failure_count)
```
