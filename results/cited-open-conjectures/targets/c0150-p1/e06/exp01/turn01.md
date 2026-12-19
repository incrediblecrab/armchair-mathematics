```python
from functools import cache, lru_cache
from itertools import product
from hashlib import sha256
import networkx as nx
import numpy as np

p = 998244353
W = [(0,) + tuple(pow(1 - pow(q, j, p), -1, p) for j in range(1, 27))
     for q in (3, 9)]

def mul(a, b):
    c = [0] * (len(a) + len(b) - 1)
    for i, x in enumerate(a):
        for j, y in enumerate(b):
            c[i+j] += x*y
    return tuple(x % p for x in c)

def exclude(a, h):
    # a(z) is the root-color polynomial; return L(a) - a(z).
    assert a[0] == 0
    f = sum(x*y for x, y in zip(a, W[h], strict=False)) % p
    return (f,) + tuple(-x % p for x in a[1:])

def wrap(children):
    # One endpoint: open, sorted child matched-pair codes, close.
    x = 1
    for c in sorted(children):
        x = (x << c.bit_length()) | c
    return x << 1

def cat(a, b):
    return (a << b.bit_length()) | b

@cache
def size(t):
    return 1 + sum(map(size, t))

msg = {}

@cache
def variants(t):
    # Incoming edge meets the first endpoint. Each child can meet either endpoint.
    codes = set()
    for row in product(*(variants(b) for b in t)):
        for mask in range(1 << len(row)):
            a = tuple(x for j, x in enumerate(row) if not (mask >> j & 1))
            b = tuple(x for j, x in enumerate(row) if mask >> j & 1)
            c = cat(wrap(a), wrap(b))
            codes.add(c)
            if c in msg:
                continue
            hs = []
            for h in range(2):
                near = far = (0, 1)
                for x in a:
                    near = mul(near, msg[x][h])
                for x in b:
                    far = mul(far, msg[x][h])
                hs.append(exclude(mul(near, exclude(far, h)), h))
            msg[c] = tuple(hs)
    return tuple(sorted(codes))

def rowmul(a, b):
    if a.shape[-1] > b.shape[-1]:
        a, b = b, a
    n, m = a.shape[-1], b.shape[-1]
    out = np.zeros((*a.shape[:2], n+m-1), dtype=np.int64)
    for j in range(n):
        out[..., j:j+m] += a[..., j:j+1] * b
        if j % 8 == 7:
            out %= p
    return out % p

@lru_cache(maxsize=96)
def side_pool(types):
    profiles = sorted({tuple(sorted(row))
                       for row in product(*(variants(t) for t in types))})
    codes = np.array([wrap(row) for row in profiles], dtype=np.uint64)
    # Column i holds [z^(i+1)]P for this endpoint with its branches.
    polys = np.ones((2, len(profiles), 1), dtype=np.int64)
    for j in range(len(types)):
        factors = np.array([msg[row[j]] for row in profiles], dtype=np.int64)
        polys = rowmul(polys, factors.transpose(1, 0, 2))
    return codes, polys

# Joining rooted sides A,B gives L(P_A)L(P_B) - L(P_A P_B).
K = np.array([[[(w[i]*w[j] - w[i+j]) % p if i+j <= 26 else 0
                for j in range(1, 27)] for i in range(1, 27)] for w in W],
             dtype=np.int64)

def mm(a, b):
    # Eight products of canonical residues fit in signed int64.
    return sum((a[..., j:j+8] @ b[:, j:j+8, :]) % p
               for j in range(0, a.shape[-1], 8)) % p

def join(left, right):
    u, A = side_pool(left)
    v, B = side_pool(right)
    m, n = A.shape[-1], B.shape[-1]
    assert m+n == 26
    k = K[:, :m, :n]
    bt = B.transpose(0, 2, 1)
    f = mm(mm(A, k), bt) if len(u) <= len(v) else mm(A, mm(k, bt))
    keys = f[0].astype(np.uint64)*np.uint64(p) + f[1].astype(np.uint64)
    u, v = u[:, None], v[None, :]
    codes = np.where(u <= v, (u << np.uint64(2*n)) | v,
                             (v << np.uint64(2*m)) | u)
    return codes.ravel(), keys.ravel()

@cache
def corona(t):
    # Independent check: sum out each pendant leaf first.
    children = [corona(b) for b in t]
    code = cat(wrap(c for c, _ in children), wrap(()))
    hs = []
    for h in range(2):
        a = (0, W[h][1], p-1)
        for _, child in children:
            a = mul(a, child[h])
        hs.append(exclude(a, h))
    return code, hs

def centroid_shape(G):
    def rooted(v, parent):
        return tuple(sorted(rooted(u, v) for u in G[v] if u != parent))
    for v in G:
        t = rooted(v, None)
        if max(map(size, t)) <= 6:
            return t
    raise AssertionError("no centroid")

def edges_from_code(code):
    s = bin(int(code))[2:]
    pos = count = 0
    edges = []
    def pair():
        nonlocal pos, count
        a = count
        count += 2
        edges.append((a, a+1))
        for u in (a, a+1):
            assert s[pos] == "1"
            pos += 1
            while s[pos] == "1":
                edges.append((u, pair()))
            pos += 1
        return a
    pair()
    assert pos == len(s) and count == 26 and len(edges) == 25
    return edges

all_c, all_k, per_H = [], [], []
raw = 0
for H in nx.nonisomorphic_trees(13):
    t = centroid_shape(H)
    # The preimage of this unique quotient centroid is a canonical matched edge.
    # Fix its first incidence at endpoint 0. Factor repeated masks/child orbits
    # before numeric work, retaining the full pre-automorphism assignment count.
    splits = set()
    outside = 1 << sum(size(b)-1 for b in t)
    subtotal = 0
    for i in range(1 << (len(t)-1)):
        mask = i << 1
        a = tuple(x for j, x in enumerate(t) if not (mask >> j & 1))
        b = tuple(x for j, x in enumerate(t) if mask >> j & 1)
        splits.add(tuple(sorted((a, b))))
        subtotal += outside
    assert subtotal == 2048
    raw += subtotal
    rows = [join(a, b) for a, b in splits]
    c = np.concatenate([r[0] for r in rows])
    k = np.concatenate([r[1] for r in rows])
    order = np.argsort(c)
    c, k = c[order], k[order]
    same = c[:-1] == c[1:]
    assert np.all(k[:-1][same] == k[1:][same])
    keep = np.r_[True, ~same]
    c, k = c[keep], k[keep]
    cc = cat(wrap(()), wrap(corona(b)[0] for b in t))
    idx = np.searchsorted(c, np.uint64(cc))
    _, hs = corona(t)
    assert c[idx] == cc and int(k[idx]) == hs[0][0]*p + hs[1][0]
    all_c.append(c)
    all_k.append(k)
    per_H.append(len(c))

assert len(per_H) == 1301 and raw == 2664448
codes = np.concatenate(all_c)
keys = np.concatenate(all_k)
all_c.clear()
all_k.clear()
assert len(np.unique(codes)) == len(codes)
print("quotients, raw assignments, distinct unrooted codes, corona checks:",
      len(per_H), raw, len(codes), len(per_H))
print("min/max distinct expansions per quotient:", min(per_H), max(per_H))
for label, x in [("q=3", keys // np.uint64(p)), ("q=9", keys % np.uint64(p))]:
    _, counts = np.unique(x, return_counts=True)
    print(label, "distinct residues, colliding unordered pairs, max bucket:",
          len(counts), int(np.sum(counts*(counts-1)//2)), int(max(counts)))

order = np.argsort(keys)
sk = keys[order]
ties = np.flatnonzero(sk[:-1] == sk[1:])
print("distinct residue pairs, minimum sorted packed gap:",
      len(sk)-len(ties), int(np.diff(sk).min()))
print("SHA256 of sorted F(3)*p+F(9), little-endian uint64:",
      sha256(sk.astype("<u8", copy=False).tobytes()).hexdigest())
for j in ties[:10]:
    print("CANDIDATE", divmod(int(sk[j]), p),
          edges_from_code(codes[order[j]]), edges_from_code(codes[order[j+1]]))
```
