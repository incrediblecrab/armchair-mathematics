```python
from collections import Counter, defaultdict
from functools import lru_cache
from time import monotonic

started = monotonic()
E = (1, 1, 1)
S = "abc"

# Coordinates are <alpha_i^vee, g^{-1}rho>. A negative coordinate
# is exactly a right descent. The regular orbit distinguishes elements.
def group(h):
    def step(p, s):
        a, b, c = p
        if s == "a":
            return -a, b + 2*a, c + h*a
        if s == "b":
            return a + b, -b, c + b
        return a + h*c, b + 2*c, -c

    @lru_cache(maxsize=60000)
    def val(word):
        return step(val(word[:-1]), word[-1]) if word else E

    @lru_cache(maxsize=60000)
    def red(p):
        if p == E:
            return ""
        s = next(s for s, n in zip(S, p) if n < 0)
        return red(step(p, s)) + s

    @lru_cache(maxsize=12000)
    def down(p):
        r = red(p)
        d = tuple(val(r[:i] + r[i+1:]) for i in range(len(r)))
        assert len(set(d)) == len(r)
        return d

    return step, val, red, down

oldstep, oldval, oldred, olddown = group(0)
step, val, red, down = group(2)

def desc(p):
    return sum(1 << i for i in range(3) if p[i] < 0)

def leq(x, reduced_top):
    for s in reversed(reduced_top):
        if x["abc".index(s)] < 0:
            x = step(x, s)
    return x == E

def graph(x, w):
    # Enumerate [x,w] downwards. For u >= x all upward neighbors in
    # I_w are in this interval; its other full-ideal neighbors number l(u).
    lx = len(red(x))
    up = {w: []}
    todo = [w]
    rejected = set()
    while todo:
        v = todo.pop()
        if v == x:
            continue
        for u in down(v):
            if u in rejected:
                continue
            if u not in up:
                if x != E and (len(red(u)) < lx or not leq(x, red(u))):
                    rejected.add(u)
                    continue
                up[u] = []
                todo.append(u)
            up[u].append(v)
    assert x in up
    degree = {u: len(red(u)) + len(vs) for u, vs in up.items()}
    assert min(degree.values()) >= len(red(w))
    return up, degree

def row(u, degree):
    return (red(u), len(red(u)), degree[u])

def certificate(x, w, up, degree):
    L = len(red(w))
    K = desc(x) & desc(w)
    eligible = [u for u in up[x] if desc(u) & K == K]
    pos = [u for u in degree if degree[u] > L and leq(x, red(u))]
    key = lambda u: (len(red(u)), red(u))
    return dict(x=row(x, degree), w=red(w), L=L,
                K="".join(s for i, s in enumerate(S) if K >> i & 1),
                interval_size=sum(leq(x, red(u)) for u in degree),
                positive_count=len(pos),
                first_witness=row(min(pos, key=key), degree) if pos else None,
                eligible=[row(u, degree) for u in sorted(eligible, key=key)])

seed = "babcbabcbab"
sw = val(seed)
assert len(red(sw)) == len(seed)
su, sd = graph(E, sw)
# Independently check the vertex set by all subword products.
sub = {E}
for s in seed:
    sub |= {step(p, s) for p in sub}
assert sub == set(su)
print("SEED full ideal size", len(sd), "degree histogram", sorted(Counter(sd.values()).items()))
y = val("bacbabcb")
for r in ("abacb", "abcab"):
    x = val(r)
    print("SEED", r, certificate(x, sw, su, sd))
    print("named endpoint", row(y, sd), "adjacent upward", y in su[x],
          "left difference", red(val("bacbabcb" + r[::-1])))
print(flush=True)

# Reconstruct the old sample from its defining property, not from
# selected names of witnesses. Number the entire radius-32 ball by BFS.
elts = [E]
index = {E: 0}
length = [0]
for p in elts:
    l = length[index[p]]
    if l == 32:
        continue
    for s, n in zip(S, p):
        if n > 0:
            v = oldstep(p, s)
            if v not in index:
                index[v] = len(elts)
                elts.append(v)
                length.append(l+1)

def bits(mask):
    while mask:
        b = mask & -mask
        yield b.bit_length()-1
        mask ^= b

N = len(elts)
ideal = [0]*N
upmask = [0]*N
covers = [0]*N
rankmask = [0]*33
allowed = [0]*8
for i, p in enumerate(elts):
    b = 1 << i
    l = length[i]
    ideal[i] = b
    rankmask[l] |= b
    for k in range(8):
        if desc(p) & k == k:
            allowed[k] |= b
    for q in olddown(p):
        j = index[q]
        assert length[j] < l
        ideal[i] |= ideal[j]
        upmask[j] |= b
        if length[j]+1 == l:
            covers[j] |= b

pairs = defaultdict(list)
oldstats = Counter()
for iw, I in enumerate(ideal):
    L = length[iw]
    positive = below_positive = 0
    for ix in bits(I):
        d = length[ix] + (upmask[ix] & I).bit_count()
        assert d >= L
        if d > L:
            positive |= 1 << ix
            below_positive |= ideal[ix]
    for ix in bits(below_positive & ~positive):
        k = desc(elts[ix]) & desc(elts[iw])
        detectors = upmask[ix] & positive & allowed[k]
        if covers[ix] & detectors:
            oldstats[1] += 1
        elif length[ix]+3 <= L and rankmask[length[ix]+3] & detectors:
            oldstats[3] += 1
            pairs[L].append((iw, ix))
        else:
            raise AssertionError(("unexpected old pair", oldred(elts[ix]), oldred(elts[iw])))
print("OLD tops, comparable pairs, first jumps", N, sum(I.bit_count() for I in ideal), oldstats)
print("OLD jump-three pairs by length", [(L, len(v)) for L, v in sorted(pairs.items())], flush=True)
assert oldstats == {1: 1652, 3: 96}

# Every old reduced expression ends at an old right descent. Appending
# that letter to all lifts of the parent gives exactly all distinct lifts.
@lru_cache(None)
def lifts(p):
    if p == E:
        return frozenset((E,))
    return frozenset(step(v, s) for s, n in zip(S, p) if n < 0
                     for v in lifts(oldstep(p, s)))

total = Counter()
first_critical = None
for L in sorted(pairs):
    counts = Counter()
    for iw, ix in pairs[L]:
        ww = sorted(lifts(elts[iw]), key=red)
        xx = sorted(lifts(elts[ix]), key=red)
        counts["Cartesian"] += len(ww)*len(xx)
        for w in ww:
            rw = red(w)
            assert len(rw) == L
            for x in xx:
                if monotonic()-started > 265:
                    print("PAUSE before", L, oldred(elts[iw]), oldred(elts[ix]), rw, red(x),
                          "completed smaller lengths", dict(total), "partial length", dict(counts),
                          flush=True)
                    raise SystemExit
                if not leq(x, rw):
                    continue
                counts["comparable"] += 1
                lx = len(red(x))
                assert lx == length[ix]
                k = desc(x) & desc(w)
                assert k & 5 != 5  # {a,c} is not spherical in the lift.
                u, d = graph(x, w)
                if d[x] > L:
                    counts["positive start"] += 1
                elif max(d.values()) == L:
                    counts["witness-free"] += 1
                else:
                    det = [v for v in u[x] if desc(v) & k == k and d[v] > L]
                    if not det:
                        print("COUNTEREXAMPLE from old (x,w)", oldred(elts[ix]), oldred(elts[iw]))
                        print(certificate(x, w, u, d), flush=True)
                        raise SystemExit
                    jump = min(len(red(v))-lx for v in det)
                    counts["critical jump "+str(jump)] += 1
                    if first_critical is None:
                        first_critical = certificate(x, w, u, d)
                        print("FIRST LIFTED CRITICAL PAIR", first_critical, flush=True)
    total.update(counts)
    print("DONE length", L, dict(counts), flush=True)
print("EXHAUSTED all 96 old pairs; lifted totals", dict(total), flush=True)
```
