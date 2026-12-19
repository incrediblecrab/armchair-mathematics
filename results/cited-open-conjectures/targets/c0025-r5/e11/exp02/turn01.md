```python
from collections import Counter
from fractions import Fraction
from itertools import combinations
from math import prod
import numpy as np

def span(basis):
    a = [0]
    for b in basis:
        a += [x ^ b for x in a]
    return a

def mv(A, x):
    y = 0
    while x:
        b = x & -x
        y ^= A[b.bit_length() - 1]
        x ^= b
    return y

def mul(A, B):
    return tuple(mv(A, b) for b in B)

def tr(A):
    return tuple(sum(((v >> i) & 1) << j for j, v in enumerate(A))
                 for i in range(len(A)))

def pack(A):
    return sum(int(x) << (8*j) for j, x in enumerate(A))

def unpack(x, d):
    return tuple((x >> (8*j)) & 255 for j in range(d))

def eye(d):
    return tuple(1 << j for j in range(d))

def pull(A, B):
    return mul(tr(A), mul(B, A))

def sp(d):
    m = d // 2
    return (1 << (m*m)) * prod((1 << (2*i))-1 for i in range(1, m+1))

G = sp(8)
I = eye(8)
J = tuple(1 << (j ^ 1) for j in range(8))
ip = np.uint64(pack(I))

# Enumerate unordered compatible fields by conjugating one scalar generator.
X = tuple((1 << (j ^ 2)) ^ ((1 << j) if j & 2 else 0) for j in range(8))
assert pack(mul(X, X)) == pack(X) ^ pack(I)
Y = mul(J, X)
assert Y == tr(Y) and not any((y >> j) & 1 for j, y in enumerate(Y))

units = [tuple((1 << i) if k == j else 0 for k in range(8))
         for j in range(8) for i in range(8)]

def lut(images):
    return np.array([span(images[i:i+8]) for i in range(0, 64, 8)],
                    dtype=np.uint64)

def apply_lut(t, a):
    digits = np.ascontiguousarray(a, dtype="<u8").view(np.uint8).reshape(-1, 8)
    z = np.zeros(len(a), dtype=np.uint64)
    for j in range(8):
        z ^= t[j, digits[:, j]]
    return z

trans = []
for v in range(1, 256):
    if v.bit_count() <= 2:
        dual = mv(J, v)
        T = tuple(b ^ (v if dual & b else 0) for b in I)
        trans.append(lut([pack(mul(T, mul(E, T))) for E in units]))

front = np.array([min(pack(X), pack(X) ^ pack(I))], dtype=np.uint64)
fields = front.copy()
while len(front):
    images = []
    for t in trans:
        a = apply_lut(t, front)
        images.append(np.minimum(a, a ^ ip))
    front = np.setdiff1d(np.unique(np.concatenate(images)), fields, assume_unique=True)
    fields = np.union1d(fields, front)
assert len(fields) == G // (2 * 4**4 * (4**2-1) * (4**4-1)) == 24192
print("field pairs:", len(fields), flush=True)

# Rational canonical blocks over F2, with each non-self-reciprocal
# primary block accompanied by its reciprocal partner.
def rem(a, b):
    while a.bit_length() >= b.bit_length():
        a ^= b << (a.bit_length()-b.bit_length())
    return a

def pmul(a, b):
    z = 0
    while b:
        if b & 1:
            z ^= a
        a <<= 1
        b >>= 1
    return z

def ppow(f, e):
    z = 1
    for _ in range(e):
        z = pmul(z, f)
    return z

packets = []
for d in range(1, 9):
    for f in range((1 << d)+1, 2 << d, 2):
        if any(rem(f, h) == 0 for k in range(1, d//2+1)
               for h in range((1 << k)+1, 2 << k, 2)):
            continue
        r = int(bin(f)[2:][::-1], 2)
        if f > r:
            continue
        for e in range(1, 8//d+1):
            if (f, e) == (3, 1):
                continue
            block = ((f, e),) if f == r else ((f, e), (r, e))
            if len(block)*d*e <= 8:
                packets.append((len(block)*d*e, block))

def types(start=0, left=8, blocks=()):
    if left % 2 == 0:
        yield blocks, left
    for j in range(start, len(packets)):
        cost, extra = packets[j]
        if cost <= left:
            yield from types(j, left-cost, blocks+extra)

def block_data(blocks):
    p = [ppow(f, e) for f, e in blocks]
    n = [z.bit_length()-1 for z in p]
    off = [sum(n[:i]) for i in range(len(n))]
    A = tuple(rem(2 << k, z) << o for z, m, o in zip(p, n, off) for k in range(m))
    return A, p, n, off

def glcentral(blocks):
    c = 1
    for f in {f for f, e in blocks}:
        q = 1 << (f.bit_length()-1)
        es = [e for h, e in blocks if h == f]
        ms = Counter(es).values()
        c *= q**(sum(min(a, b) for a in es for b in es)
                 - sum(m*(m+1)//2 for m in ms))
        c *= prod(q**j-1 for m in ms for j in range(1, m+1))
    return c

def central_generators(blocks, p, n, off):
    for i, (f, ei) in enumerate(blocks):
        for j, (h, ej) in enumerate(blocks):
            if h != f:
                continue
            if i == j:
                choices = (z for z in range(2, 1 << n[i]) if rem(z, f))
            else:
                base = ppow(f, max(0, ei-ej))
                choices = (base << k for k in range((f.bit_length()-1)*min(ei, ej)))
            for z in choices:
                T = list(eye(sum(n)))
                for k in range(n[j]):
                    u = off[j]+k
                    if i == j:
                        T[u] = z << off[i]
                    else:
                        T[u] ^= z << off[i]
                    z = rem(z << 1, p[i])
                yield tuple(T)

def invariant_basis(A):
    d = len(A)
    piv, basis = {}, []
    for i, j in combinations(range(d), 2):
        src = (1 << (8*i+j)) | (1 << (8*j+i))
        img = pack(pull(A, unpack(src, d))) ^ src
        while img:
            k = img.bit_length()-1
            if k not in piv:
                piv[k] = img, src
                break
            a, b = piv[k]
            img ^= a
            src ^= b
        else:
            basis.append(src)
    return basis

def form_orbits(A, generators):
    d = len(A)
    basis = invariant_basis(A)
    forms = span(basis)
    index = {x:i for i, x in enumerate(forms)}
    maps = {tuple(index[pack(pull(T, unpack(b, d)))] for b in basis)
            for T in generators}
    maps.discard(eye(len(basis)))
    P = np.array([span(m) for m in maps], dtype=np.int32)
    seen = np.zeros(len(forms), dtype=bool)
    for i, b in enumerate(forms):
        if seen[i]:
            continue
        seen[i] = True
        orbit = 1
        todo = np.array([i], dtype=np.int32)
        while len(todo) and len(P):
            z = np.unique(P[:, todo])
            todo = z[~seen[z]]
            seen[todo] = True
            orbit += len(todo)
        B = unpack(b, d)
        if len(set(span(B))) == 1 << d:
            yield B, orbit

def standardize(A, B):
    def pair(x, y):
        return (x & mv(B, y)).bit_count() & 1
    S, W = [], list(I)
    while W:
        u = W.pop(0)
        v = W.pop(next(i for i, w in enumerate(W) if pair(u, w)))
        S.extend((u, v))
        W = [w ^ (u if pair(v, w) else 0) ^ (v if pair(u, w) else 0) for w in W]
    assert pull(tuple(S), B) == J
    inv = {x:i for i, x in enumerate(span(S))}
    return tuple(inv[mv(A, w)] for w in S)

classes = []
for blocks, s in types():
    A, p, n, off = block_data(blocks)
    d = len(A)
    # Split off the s trivial size-one blocks. The fixed-space radical
    # has dimension r; there are 2^(s*r) complements to it.
    r = sum(f == 3 for f, e in blocks)
    c = glcentral(blocks) * sp(s) * (1 << (s*r))
    for B, orbit in form_orbits(A, central_generators(blocks, p, n, off)):
        assert c % orbit == 0
        g = standardize(A + I[d:], B + J[d:])
        assert pull(g, J) == J
        classes.append((g, c//orbit))

print("parent classes:", len(classes), "total class size:",
      sum(G//c for _, c in classes), flush=True)
assert len(classes) == 81 and all(G % c == 0 for _, c in classes)
assert sum(G//c for _, c in classes) == G

D = linear_inc = exchange_inc = 0
class_counts, element_counts, missing = Counter(), Counter(), Counter()
for g, c in classes:
    t = lut([pack(mul(g, E)) ^ pack(mul(E, g)) for E in units])
    comm = apply_lut(t, fields)
    a = int(np.count_nonzero(comm == 0))
    b = int(np.count_nonzero(comm == np.uint64(pack(g))))
    size = G//c
    tag = ("neither", "exchange only", "linear only", "both")[2*bool(a)+bool(b)]
    class_counts[tag] += 1
    element_counts[tag] += size
    linear_inc += a*size
    exchange_inc += b*size
    if not (a or b):
        missing[c] += 1
        D += size

assert linear_inc == exchange_inc == G//2
print("classes by test:", dict(class_counts))
print("elements by test:", dict(element_counts))
print("deranged centralizer order -> number of classes:", sorted(missing.items()))
print("linear and exchange incidences:", linear_inc, exchange_inc)
print("D, |G|, delta, 325D-89|G|:", D, G, Fraction(D, G), 325*D-89*G)
```
