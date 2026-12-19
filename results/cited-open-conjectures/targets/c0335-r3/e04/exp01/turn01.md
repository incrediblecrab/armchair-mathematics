```python
from itertools import combinations_with_replacement
from collections import Counter
from functools import lru_cache

SCALE = 10**15
CHECK = {4, 8, 16, 32, 48, 64, 96, 128}

def complete(n):
    return [-1] + [max(0, (v-2)//2) for v in range(1, n)]

def masked(bits):
    p = complete(46)
    for i, b in enumerate(bits):
        if b == "1":
            p.extend([22+i, 22+i])
    return p

def subdivide(p, v):
    # Insert the new vertex immediately before the old child v.
    return p[:v] + [p[v], v] + [u + (u >= v) for u in p[v+1:]]

codes = {}
def code(children):
    key = tuple(sorted(children))
    if key not in codes:
        codes[key] = len(codes)
    return codes[key]

def orbit_keys(p):
    # An unrooted marked edge is determined by the unordered pair of
    # rooted components obtained by deleting it.
    n = len(p)
    ch = [[] for _ in p]
    for v in range(1, n):
        ch[p[v]].append(v)
    down, up = [0]*n, [0]*n
    for v in reversed(range(n)):
        down[v] = code(down[w] for w in ch[v])
    keys = [None]*n
    for v in range(1, n):
        u = p[v]
        others = [down[w] for w in ch[u] if w != v]
        if u:
            others.append(up[u])
        up[v] = code(others)
        keys[v] = tuple(sorted((up[v], down[v])))
    return keys

def dx(p, x):
    # Subtree masses give (Dx)[0] and the exact difference across each edge.
    n = len(p)
    s = x.copy()
    for v in range(n-1, 0, -1):
        s[p[v]] += s[v]
    total = s[0]
    y = [sum(s[1:])] + [0]*(n-1)
    for v in range(1, n):
        y[v] = y[p[v]] + total - 2*s[v]
    return y

def bounds(p):
    x = [1]*len(p)
    for m in range(129):
        y = dx(p, x)
        if m in CHECK:
            nums = [a*SCALE for a in y]
            lo = min(a//b for a, b in zip(nums, x))
            hi = max(-((-a)//b) for a, b in zip(nums, x))
            yield m, lo, hi
        x = y

@lru_cache(None)
def isolated_root(p, digits):
    import sympy as sp
    n = len(p)
    cols = [dx(p, [int(i == j) for i in range(n)]) for j in range(n)]
    poly = sp.Matrix(cols).charpoly().as_poly()
    return poly.intervals(eps=sp.Rational(1, 10**digits))[-1][0]

def interval_string(a, b):
    def fmt(x):
        return ("-" if x < 0 else "") + f"{abs(x)//SCALE}.{abs(x)%SCALE:015d}"
    return "[" + fmt(a) + ", " + fmt(b) + "]"

def experiment():
    words = ["0", "1"]
    for _ in range(3):
        words = [a+b for a,b in combinations_with_replacement(words, 2)]
    masks = ["".join(t) for t in combinations_with_replacement(words, 3)]
    assert len(masks) == len(set(masks)) == 1771

    comp = {}
    for k in range(25):
        n = 47 + 2*k
        c = complete(n)
        even = c[:-1]
        keys = orbit_keys(even)
        # In C the parent of the very last leaf is the unique unary vertex.
        v = c[-1]
        assert even.count(v) == 0
        cm, cl, cu = next(z for z in bounds(c) if z[2]-z[1] <= 4)
        comp[k] = (min(keys[1:]), keys[v], cm, cl, cu)

    seen_even, sign_at, counts = set(), Counter(), Counter()
    best, lower = {}, {}
    skipped_even = skipped_C = root_fallback = 0

    for bits in masks:
        k = bits.count("1")
        p = masked(bits)
        keys = orbit_keys(p)
        even_key = min(keys[1:])
        if even_key in seen_even:
            skipped_even += 1
            continue
        seen_even.add(even_key)
        ce, target, cm, cl, cu = comp[k]
        seen_edges = set()
        parents = set(p[1:])
        for v in range(1, len(p)):
            key = keys[v]
            if key in seen_edges:
                continue
            seen_edges.add(key)
            if key == target:
                skipped_C += 1
                continue
            kind = ("complete" if even_key == ce else "noncomplete",
                    "interior" if v in parents else "pendant")
            group = (k, kind)
            counts[group] += 1
            t = subdivide(p, v)
            assert len(t) == 47+2*k
            first = None
            for m, tl, tu in bounds(t):
                gl, gu = tl-cu, tu-cl
                if gu < 0:
                    print("REVERSAL: k, mask, original edge:", k, bits, (p[v], v))
                    print("T:", m, interval_string(tl, tu), "C:", cm, interval_string(cl, cu))
                    return
                if gl > 0:
                    if first is None:
                        first = m
                    if (group in best and gl > best[group][0]) or gu-gl <= 32:
                        break
            if first is None:
                root_fallback += 1
                import sympy as sp
                c = tuple(complete(len(t)))
                for digits in (24, 48, 96, 192):
                    a,b = isolated_root(tuple(t), digits)
                    d,e = isolated_root(c, digits)
                    if b < d:
                        print("REVERSAL via exact root isolation:", bits, (p[v], v), (a,b), (d,e))
                        return
                    if a > e:
                        first = "isolated"
                        gl, gu = int(sp.floor((a-e)*SCALE)), int(sp.ceiling((b-d)*SCALE))
                        break
                if first is None:
                    print("UNRESOLVED:", bits, (p[v],v))
                    return
            sign_at[first] += 1
            lower[group] = min(gl, lower.get(group, gl))
            if group not in best or gu < best[group][0]:
                best[group] = (gu, bits, (p[v], v), m, tl, tu)

    def summary(groups):
        g = min(groups, key=lambda g: best[g][0])
        gu, bits, edge, m, tl, tu = best[g]
        gl = min(lower[h] for h in groups)
        _, _, cm, cl, cu = comp[g[0]]
        return (sum(counts[h] for h in groups), interval_string(gl, gu),
                g, bits, edge, "T", m, interval_string(tl, tu),
                "C", cm, interval_string(cl, cu))

    print("rooted masks, distinct unrooted seeds, duplicate masks, skipped copies of C:",
          len(masks), len(seen_even), skipped_even, skipped_C)
    print("sign certificates by first checked m:", sign_at, "root isolations:", root_fallback)
    print("global:", summary(list(best)))
    for kind in sorted({g[1] for g in best}):
        print(kind, summary([g for g in best if g[1] == kind]))
    for k in range(25):
        print("n =", 47+2*k, "rivals, minimum gap, winning class:",
              summary([g for g in best if g[0] == k])[:3])

experiment()
```
