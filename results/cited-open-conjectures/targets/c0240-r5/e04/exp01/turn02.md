```python
from functools import lru_cache
from math import gcd
from random import Random
from time import monotonic

n = 24
misses = [0x24926f, 0x2492dd, 0x24924f, 0x11111b, 0x111139, 0x145147,
          0x14516d, 0x24965d, 0x24925d, 0x24925b, 0x24926b, 0x24964d]

def bits(x):
    while x:
        a = x & -x
        yield a.bit_length() - 1
        x ^= a

def shifts(w, x):
    full = (1 << w) - 1
    return {((x << t) & full) | (x >> (w-t)) for t in range(w)}

def rank(vectors):
    p = {}
    for x in vectors:
        while x and x.bit_length() in p:
            x ^= p[x.bit_length()]
        if x:
            p[x.bit_length()] = x
    return len(p)

@lru_cache(None)
def flag(w, edges):
    # For every edge E of size s, the first s rows restricted to E
    # must be independent. Prefix row operations preserve this requirement.
    edges = tuple(sorted(set(edges) - {0}, key=lambda e: (e.bit_count(), e)))
    if not edges:
        return ()
    rng = Random(839*w + sum(edges))
    end = monotonic() + 1.5
    maxs = max(e.bit_count() for e in edges)

    def visit(rows, pivots, span):
        if len(rows) == maxs:
            return rows
        active = [e for e in edges if e.bit_count() > len(rows)]
        forbidden = [(e, {x & e for x in span}) for e in active]
        free = ((1 << w) - 1) ^ pivots
        opts = []
        x = free
        while x:
            opts.append(x)
            x = (x-1) & free
        rng.shuffle(opts)
        for v in opts:
            if monotonic() >= end:
                raise TimeoutError
            if all((v & e) not in bad for e, bad in forbidden):
                ans = visit(rows + (v,), pivots | (v & -v),
                            span + tuple(v ^ x for x in span))
                if ans is not None:
                    return ans
        return None

    try:
        ans = visit((), 0, (0,))
    except TimeoutError:
        return None
    if ans is not None:
        assert all(rank(v & e for v in ans[:e.bit_count()]) == e.bit_count()
                   for e in edges)
    return ans

def fibre_matrix(b, d):
    m = n // d
    fibres = [sum(1 << j for j in range(m) if b >> (d*j+i) & 1)
              for i in range(d)]
    inner = flag(m, tuple(sorted(set().union(*(shifts(m, f) for f in fibres)))))
    if inner is None:
        return None
    rows = []
    outer_cert = []
    for h, row in enumerate(inner, 1):
        layer = sum(1 << i for i, f in enumerate(fibres) if f.bit_count() >= h)
        outer = flag(d, tuple(sorted(shifts(d, layer))))
        if outer is None:
            return None
        outer_cert.append((layer, outer))
        for u in outer:
            rows.append(sum(1 << (d*j+i) for i in bits(u) for j in bits(row)))
    cols = [sum(1 << h for h, row in enumerate(rows) if row >> i & 1)
            for i in range(n)]
    return cols, inner, outer_cert

def certify(b, cols):
    r = b.bit_count()
    bb = list(bits(b))
    outside = list(bits(((1 << n)-1) ^ b))
    coords = {0: 0}
    for h, i in enumerate(bb):
        coords.update({x ^ cols[i]: y ^ (1 << h) for x, y in coords.items()})
    assert len(coords) == 1 << r
    a = [coords[x] for x in cols]
    assert [a[i] for i in bb] == [1 << j for j in range(r)]
    dual = [0]*n
    for j, i in enumerate(outside):
        dual[i] = 1 << j
        for h in bits(a[i]):
            dual[bb[h]] |= 1 << j
    for e in shifts(n, b):
        assert rank(a[i] for i in bits(e)) == r
        assert rank(dual[i] for i in bits(((1 << n)-1) ^ e)) == n-r

def joint_orbit(b):
    orb = set()
    for u in range(n):
        if gcd(n,u) == 1:
            orb.update(shifts(n, sum(1 << ((u*i) % n) for i in bits(b))))
    return orb | {((1 << n)-1) ^ x for x in orb}

seen = set()
covered = set()
remain = []
for b in misses:
    orbit = joint_orbit(b)
    assert seen.isdisjoint(orbit)
    seen.update(orbit)
    for d in (3, 4, 6, 2, 8, 12):
        result = fibre_matrix(b, d)
        if result is not None:
            cols, inner, outer = result
            certify(b, cols)
            covered.update(orbit)
            print("VERIFIED primal+dual", hex(b), "orbit", len(orbit), "d", d,
                  "inner rows", inner, "outer (layer,rows)", outer, flush=True)
            break
    else:
        remain.append(hex(b))
        print("FIBRE SEARCH MISS (not UNSAT)", hex(b), flush=True)
assert len(seen) == (1 << 24) - 16775344
print("n=24 verified classes", 47450 + len(misses)-len(remain),
      "verified labelled masks", 16775344 + len(covered), "unresolved", remain)
```
