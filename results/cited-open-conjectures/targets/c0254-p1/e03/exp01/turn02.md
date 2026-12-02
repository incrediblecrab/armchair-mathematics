```python
from functools import lru_cache
from itertools import product

# Suppress chains of non-root degree-two sites in a bridgeless core.
# For word w of A/B sites on one such path, a table entry records all
# half-imbalances contributed by its internal sites AND their gadgets.
# Index bits: left endpoint, its neighbor, right endpoint's neighbor,
# right endpoint. Endpoint weights and legality are handled at junctions.
OFFSET = 64
ZERO = 1 << OFFSET

def idx(l, a, b, r):
    return 8*l + 4*a + 2*b + r

empty = [0]*16
for l, r in product(range(2), repeat=2):
    empty[idx(l, r, l, r)] = ZERO
empty = tuple(empty)

def append(t, letter):
    ans = [0]*16
    for i, bits in enumerate(t):
        if not bits:
            continue
        p, c = (i >> 1) & 1, i & 1
        for r in range(2):
            if p == c == r:
                continue
            if letter == "A":
                delta = bits
            else:
                assert bits & 1 == 0
                delta = bits << 1 if c else bits >> 1
                if p != c and r != c:
                    delta |= bits
            ans[(i & 12) | 2*c | r] |= delta
    return tuple(ans)

@lru_cache(None)
def table(w):
    return append(table(w[:-1]), w[-1]) if w else empty

def brute(w):
    out = [0]*16
    for x in product(range(2), repeat=len(w)+2):
        attainable = {0}
        for j, letter in enumerate(w, 1):
            same = (x[j-1] == x[j]) + (x[j+1] == x[j])
            if same == 2:
                break
            if letter == "B":
                signed = {k + 2*x[j]-1 for k in attainable}
                attainable = signed if same else signed | attainable
        else:
            i = idx(x[0], x[1], x[-2], x[-1])
            for k in attainable:
                out[i] |= 1 << (OFFSET+k)
    return tuple(out)

for n in range(7):
    for w in map("".join, product("AB", repeat=n)):
        assert table(w) == brute(w)

def contained(s, t):
    return all(not (x & ~y) for x, y in zip(s, t))

# A harder representative has entrywise SUBSETS of the original table.
# Appending either site is monotone. A finite list covering the seeds and
# its own one-letter extensions therefore covers arbitrarily long paths.
def path_basis(minlen):
    seeds = list(map("".join, product("AB", repeat=minlen)))
    basis = {}
    pending = seeds
    for depth in range(minlen, 36):
        added = []
        for w in pending:
            t = table(w)
            if any(contained(s, t) for s in basis.values()):
                continue
            for v in [v for v, s in basis.items() if contained(t, s)]:
                del basis[v]
            basis[w] = t
            added.append(w)
        pending = [w+c for w in added if w in basis for c in "AB"]
        if not pending:
            break
        if len(pending) > 4000:
            print("basis search not closed", minlen, depth, len(pending), flush=True)
            return None
    else:
        print("basis search reached depth cap", minlen, flush=True)
        return None
    def cover(w):
        return next(v for v, s in basis.items() if contained(s, table(w)))
    seeds_cert = [(s, cover(s)) for s in seeds]
    closure_cert = [(w, cover(w+"A"), cover(w+"B")) for w in basis]
    print("minimum length", minlen, "basis size", len(basis),
          "closure reached at depth", depth, "seeds covered by", seeds_cert)
    print("closure certificate (representative, covers its A-extension, covers its B-extension):",
          closure_cert, flush=True)
    return basis

def values(bits):
    return {i-OFFSET for i in range(bits.bit_length()) if bits >> i & 1}

# A cycle has a single retained junction, the black root. Its rooted
# path starts and ends there and must have at least two internal sites.
def cycle_signature(t):
    s, f = set(), set()
    for a, b in product(range(2), repeat=2):
        if a+b > 1:
            continue
        d = {1+2*k for k in values(t[idx(1, a, b, 1)])}
        s.update(d)
        if a+b == 0:
            f.update(d)
    return tuple(sorted(s)), tuple(sorted(f))

nonempty = path_basis(1)
cycles = path_basis(2)
if cycles is not None:
    print("cycle representative exact signatures:")
    for w, t in cycles.items():
        s, f = cycle_signature(t)
        print(w, "S", s, "F", f, "P", 1 in s or -1 in f)
    print("all cycle lengths and all A/B layouts certified:",
          all(1 in s or -1 in f for s, f in map(cycle_signature, cycles.values())))
```
