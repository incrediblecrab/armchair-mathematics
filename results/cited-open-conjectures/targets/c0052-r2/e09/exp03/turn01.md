```python
from collections import Counter, defaultdict
from functools import cache
from itertools import combinations
from math import comb, gcd

K, R = 21, 5

@cache
def powers(s, h):
    # [a^n] U^s V^h, setting S=1 and retaining the exponent of H.
    if s == h == 0:
        return ({0: 1},) + tuple({} for _ in range(R))
    use_v = (s == 0)
    prev = powers(0, h - 1) if use_v else powers(s - 1, h)
    out = [defaultdict(int) for _ in range(R + 1)]
    for n in range(R + 1):
        if n % 2:
            delta, c = int(not use_v), (n // 2 + 1) * (1 if use_v else 4)
        else:
            delta, c = int(use_v), n + 1
        for m in range(R + 1 - n):
            for b, v in prev[m].items():
                out[n + m][b + delta] += c * v
    return tuple(map(dict, out))

@cache
def column(p, r, k, h):
    e = p + 1 - 2*k
    f = powers(k - h, h)
    out = [((k, b), c) for b, c in f[r].items()]
    for j in range(1, min(r, K - k) + 1):
        q = r - j
        if e + q < j:
            continue
        vj = powers(0, j)
        acc = defaultdict(int)
        for n in range(q + 1):
            for b, c in f[n].items():
                for l, v in vj[q - n].items():
                    acc[b + l] += (e + n) * c * v
        factor = comb(e + q - 1, j - 1)
        for b, c in acc.items():
            w, rem = divmod(factor * c, j)
            assert rem == 0
            if w:
                out.append(((k + j, b), w))
    return tuple(out)

def insert(F, p, r):
    out = defaultdict(int)
    for (k, h), c in F.items():
        for key, w in column(p, r, k, h):
            out[key] += c * w
    return dict(out)

def direct_first_cell(first):
    # Independent check: preorder parent arrays enumerate each plane shape once.
    def shapes(par):
        if len(par) == 8:
            yield par
            return
        j = len(par) - 1
        while j >= 0:
            yield from shapes(par + (j,))
            j = par[j]
    counts = Counter()
    for par in shapes((-1,)):
        children = [[] for _ in par]
        level = [0]*8
        edges = []
        for j in range(1, 8):
            i = par[j]
            level[j] = level[i] + 1
            children[i].append(j)
            edges.append((i, j))
        for ch in children:
            edges.extend(zip(ch, ch[1:]))
        ee, oe = (sum(len(ch) % 2 == 0 and lev % 2 == s
                      for ch, lev in zip(children, level)) for s in (0, 1))
        for ones in combinations(range(1, 8), first):
            labels = [0] + [2]*7
            for j in ones:
                labels[j] = 1
            if all(labels[i] <= labels[j] for i, j in edges):
                counts[ee//2, oe//2] += 1
    return counts

def trim(a):
    while a and not a[-1]:
        a.pop()
    return a

def primitive(a):
    a = trim(list(a))
    c = gcd(*a)
    return [v//c for v in a] if c > 1 else a

def sturm(f):
    seq = [primitive(f)]
    if len(seq[0]) < 2:
        return seq
    seq.append(primitive([j*v for j, v in enumerate(seq[0]) if j]))
    while len(seq[-1]) > 1:
        a, b = seq[-2:]
        if b[-1] < 0:
            b = [-v for v in b]
        # Positive pseudo-division scaling preserves the Sturm signs.
        while len(a) >= len(b):
            shift = len(a) - len(b)
            lc, top = b[-1], a[-1]
            a = trim([lc*v for v in a[:shift]] +
                     [lc*v - top*w for v, w in zip(a[shift:-1], b[:-1])])
        if not a:
            break
        seq.append(primitive([-v for v in a]))
    return seq

def exact_quotient(a, b):
    a = list(a)
    out = [0]*(len(a) - len(b) + 1)
    while len(a) >= len(b):
        shift = len(a) - len(b)
        c, rem = divmod(a[-1], b[-1])
        assert rem == 0
        out[shift] = c
        for j, v in enumerate(b):
            a[j + shift] -= c*v
        trim(a)
    assert not a
    return out

def variations(values):
    signs = [v > 0 for v in values if v]
    return sum(a != b for a, b in zip(signs, signs[1:]))

def certificate(f):
    seq = sturm(f)
    if len(seq[-1]) > 1:
        seq = sturm(exact_quotient(seq[0], seq[-1]))
    assert len(seq[-1]) == 1
    vm = variations(b[-1] * (-1 if len(b) % 2 == 0 else 1) for b in seq)
    v0 = variations(b[0] for b in seq)
    vp = variations(b[-1] for b in seq)
    return seq[0], (vm, v0, vp)

def expand(g, d):
    row = [0]*(d + 1)
    for j, c in enumerate(g):
        for l in range(d - 2*j + 1):
            row[j + l] += c * comb(d - 2*j, l)
    return trim(row)

profiles = Counter()
hist = defaultdict(Counter)
shapes_seen = defaultdict(set)

def visit(F, word):
    depth = len(word)
    p = 7*depth
    if depth == 1:
        rows = Counter()
        for (k, h), c in F.items():
            for l in range(k - h + 1):
                rows[(p + 1 - 2*k)//2, h//2 + l] += c*comb(k - h, l)
        assert rows == direct_first_cell(word[0][0])
    if depth >= 8:
        profiles[depth] += 1
        s = p % 2
        for d in range(12, 21):
            k = d + s
            g = trim([F.get((k, s + 2*j), 0) for j in range(d//2 + 1)])
            if not g:
                hist[depth, d]["zero polynomial"] += 1
                continue
            assert all(c >= 0 for c in g)
            sf, (vm, v0, vp) = certificate(g)
            hist[depth, d][len(g)-1, len(sf)-1, vm, v0, vp, int(g[0] == 0)] += 1
            shapes_seen[depth, d].add(tuple(primitive(g)))
            if vm - vp < len(sf) - 1:
                row = expand(g, d)
                rsf, rv = certificate(row)
                assert rv[0] - rv[2] < len(rsf) - 1
                print("COUNTEREXAMPLE multiplicities =", sum(word, ()),
                      "N =", p, "i =", p//2 - d, "d =", d)
                print("gamma ascending =", g, "squarefree variations =", (vm,v0,vp))
                print("P_i ascending =", row)
                print("squarefree P_i ascending =", rsf, "variations =", rv)
                raise SystemExit
    if depth < 9:
        for a, b in ((2, 5), (5, 2)):
            child = insert(insert(F, p, a), p + a, b)
            visit(child, word + ((a, b),))

visit({(0, 0): 1}, ())
assert profiles == {8: 256, 9: 512}
assert sum(sum(c.values()) for c in hist.values()) == 6912
print("Profiles by depth:", dict(profiles))
print("Histogram key: (gamma degree, squarefree degree, V(-inf), V(0), V(+inf), zero-root flag)")
for depth in (8, 9):
    for d in range(12, 21):
        print("depth", depth, "d", d, dict(hist[depth, d]),
              "distinct primitive gammas", len(shapes_seen[depth, d]))
```
