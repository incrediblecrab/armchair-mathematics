```python
from collections import Counter, defaultdict
from fractions import Fraction
from itertools import combinations
from math import lcm, prod
import numpy as np

# Independently enumerate the complementary classes. For each GL rational
# form T, its symplectic classes are the C_GL(T)-orbits of nondegenerate
# T-invariant alternating forms J. A representative is the pair (T,J).
G = 47377612800
I = [1 << i for i in range(8)]
pairs = list(combinations(range(8), 2))
standard = sum(1 << h for h, (i, j) in enumerate(pairs) if j == (i ^ 1))
def span(cols):
    a = [0]
    for c in cols:
        a += [x ^ c for x in a]
    return a

W = [[sum((((a >> i & b >> j) ^ (a >> j & b >> i)) & 1) << h
          for h, (i, j) in enumerate(pairs)) for b in range(256)]
     for a in range(256)]

def deg(p):
    return p.bit_length() - 1
def rem(a, b):
    while a and deg(a) >= deg(b):
        a ^= b << (deg(a) - deg(b))
    return a
def mul(a, b):
    c = 0
    while b:
        if b & 1:
            c ^= a
        a, b = a << 1, b >> 1
    return c
def power(a, k):
    b = 1
    for _ in range(k):
        b = mul(b, a)
    return b

irr = []
for d in range(1, 9):
    for p in range((1 << d) + 1, 2 << d, 2):
        if all(rem(p, f) for f in irr if 2*deg(f) <= d):
            irr.append(p)
catalog = [(f, k) for f in irr for k in range(8//deg(f), 0, -1)]

def specs(n, start=0):
    if not n:
        yield ()
        return
    for i in range(start, len(catalog)):
        f, k = catalog[i]
        if k*deg(f) <= n:
            for tail in specs(n-k*deg(f), i):
                yield ((f, k),) + tail

def evalp(g, p):
    cols = []
    for v in I:
        w = 0
        for i in range(deg(p), -1, -1):
            w = g[w] ^ (v if p >> i & 1 else 0)
        cols.append(w)
    return span(cols)

def spec_of(g):
    out = []
    for f in irr:
        a = evalp(g, f)
        b, last, widths = list(range(256)), 0, []
        while True:
            b = [a[x] for x in b]
            dim = b.count(0).bit_length()-1
            if dim == last:
                break
            widths.append((dim-last)//deg(f))
            last = dim
        widths.append(0)
        for k in range(len(widths)-1, 0, -1):
            out.extend([(f, k)]*(widths[k-1]-widths[k]))
    return tuple(out)

def pulled_gram(g, spec):
    cols, space = [], {0}
    for f, k in spec:
        q = power(f, k)
        ann = evalp(g, q)
        for v in range(1, 256):
            if ann[v]:
                continue
            chain = []
            for _ in range(deg(q)):
                chain.append(v)
                v = g[v]
            ext = {a ^ b for a in space for b in span(chain)}
            if len(ext) == len(space) << deg(q):
                cols.extend(chain)
                space = ext
                break
        else:
            raise AssertionError("no cyclic summand")
    assert len(space) == 256
    return sum(((standard & W[cols[i]][cols[j]]).bit_count() & 1) << h
               for h, (i, j) in enumerate(pairs))

def parts(n, bound=10):
    if not n:
        yield ()
    for k in range(min(n, bound), 0, -1):
        for tail in parts(n-k, k):
            yield (k,) + tail

L = tuple(((1 << (i & ~1))-1) ^ (1 << i) for i in range(8)) + (255, 0)
known = defaultdict(list)
for lam in parts(10):
    p = []
    for k in lam:
        j = len(p)
        p.extend([*range(j+1, j+k), j])
    g = [0]*256
    im = [L[p[i]] ^ L[p[9]] for i in range(8)]
    for v, w in zip(span(L[:8]), span(im)):
        g[v] = w
    spec = spec_of(g)
    known[spec].append((lam, pulled_gram(g, spec)))

def nullbasis(rows):
    piv = {}
    for r in rows:
        while r:
            k = deg(r)
            if k not in piv:
                piv[k] = r
                break
            r ^= piv[k]
    free = [h for h in range(28) if h not in piv]
    basis = []
    for h in free:
        x = 1 << h
        for k in sorted(piv):
            x |= ((x & piv[k]).bit_count() & 1) << k
        basis.append(x)
    return free, basis

def npspan(cols):
    a = np.empty(1 << len(cols), dtype=np.uint32)
    a[0] = 0
    for i, c in enumerate(cols):
        n = 1 << i
        np.bitwise_xor(a[:n], c, out=a[n:2*n])
    return a

def matching_masks(vertices):
    if not vertices:
        yield 0
        return
    i, *rest = vertices
    for j in rest:
        for m in matching_masks([v for v in rest if v != j]):
            yield m | (1 << pairs.index((i, j)))
pfaffian = list(matching_masks(list(range(8))))

def blocks_of(spec):
    off, blocks, T = 0, [], []
    for f, k in spec:
        q = power(f, k)
        s = deg(q)
        blocks.append((f, k, q, s, off))
        T.extend(rem(2 << h, q) << off for h in range(s))
        off += s
    return blocks, T

def centralizer_order_GL(spec):
    exponent, odd = 0, 1
    for f in {f for f, k in spec}:
        ks = [k for p, k in spec if p == f]
        exponent += deg(f)*sum(min(i, j) for i in ks for j in ks)
        for m in Counter(ks).values():
            for i in range(1, m+1):
                e = i*deg(f)
                exponent -= e
                odd *= (1 << e)-1
    return odd << exponent

def module_generators(blocks):
    # Units on cyclic summands, and elementary off-diagonal
    # homomorphisms, generate the automorphisms of each primary module.
    for f, k, q, s, o in blocks:
        for p, l, r, t, u in blocks:
            if f != p:
                continue
            if o == u:
                values = (a for a in range(2, 1 << s) if rem(a, f))
            else:
                base = power(f, max(l-k, 0))
                values = (base << h for h in range(min(s, t)))
            for a in values:
                P = I.copy()
                for h in range(s):
                    if o == u:
                        P[o+h] = a << u
                    else:
                        P[o+h] ^= a << u
                    a = rem(a << 1, r)
                yield P

def order(g):
    seen, ans = set(), 1
    for i in range(256):
        if i not in seen:
            j, n = i, 0
            while j not in seen:
                seen.add(j)
                j, n = g[j], n+1
            ans = lcm(ans, n)
    return ans

records = []
for spec in specs(8):
    if Counter(spec) != Counter((int(bin(f)[2:][::-1], 2), k) for f, k in spec):
        continue
    if spec in [((3, 1),)*8, ((3, 2),)+((3, 1),)*6]:
        # Identity and rank-one transvections each constitute one class.
        identity = len(spec) == 8
        records.append((1 if identity else 2, spec, known[spec][0][1],
                        G if identity else G//255, [x for x, _ in known[spec]]))
        continue
    blocks, T = blocks_of(spec)
    free, basis = nullbasis([W[T[i]][T[j]] ^ (1 << h)
                             for h, (i, j) in enumerate(pairs)])
    assert len(free) <= 18
    forms = npspan(basis)
    nonsingular = np.zeros(len(forms), dtype=bool)
    for m in pfaffian:
        nonsingular ^= (forms & m) == m
    if not nonsingular.any():
        assert not known[spec]
        continue
    actions = set()
    for P in module_generators(blocks):
        rows = [W[P[i]][P[j]] for i, j in (pairs[h] for h in free)]
        act = tuple(sum(((r & b).bit_count() & 1) << j for j, r in enumerate(rows))
                    for b in basis)
        actions.add(act)
    actions.discard(tuple(1 << i for i in range(len(free))))
    moves = [npspan(a) for a in actions]
    labels = np.full(len(forms), -1, dtype=np.int32)
    htypes = []
    for lam, gram in known[spec]:
        idx = sum(((gram >> h) & 1) << j for j, h in enumerate(free))
        assert int(forms[idx]) == gram and nonsingular[idx]
        htypes.append((lam, idx))
    cgl, ordT = centralizer_order_GL(spec), order(span(T))
    for root in np.flatnonzero(nonsingular):
        if labels[root] >= 0:
            continue
        labels[root] = root
        front = np.array([root])
        count = 1
        while len(front):
            chunks = []
            for a in moves:
                y = a[front]
                y = y[labels[y] < 0]
                if len(y):
                    labels[y] = root
                    chunks.append(y)
                    count += len(y)
            if not chunks:
                break
            front = np.concatenate(chunks)
        assert cgl % count == 0
        c = cgl//count
        assert G % c == 0
        records.append((ordT, spec, int(forms[root]), c,
                        [lam for lam, idx in htypes if labels[idx] == root]))
    assert np.array_equal(labels >= 0, nonsingular)

miss = sorted(row for row in records if not row[-1])
D = sum(G//r[3] for r in miss)
assert sum(G//r[3] for r in records) == G
assert sum(len(r[-1]) for r in records) == 42
assert len(records)-len(miss) == 40 and D == 27259945195
print("Missed classes: order | elementary divisors (hex polynomial, exponent) | Gram mask (hex) | centralizer")
for o, spec, gram, c, _ in miss:
    print(o, " ".join(f"{f:x}^{k}" for f, k in spec), f"{gram:07x}", c, sep=" | ")
print("Total classes, missed classes, D, delta:", len(records), len(miss), D, Fraction(D, G))
print("Order-17 missed mass:", sum(Fraction(1, r[3]) for r in miss if r[0] == 17))
```
