```python
from itertools import permutations, combinations
from collections import Counter

def table(a):
    return a + bytes(range(len(a), 256))

def mul(a, b):  # apply a first
    return a.translate(table(b))

def inv(a):
    return bytes(a.index(i) for i in range(len(a)))

def cycles(a):
    todo = set(range(len(a)))
    ans = []
    while todo:
        i = min(todo)
        c = []
        while i in todo:
            c.append(i)
            todo.remove(i)
            i = a[i]
        if len(c) > 1:
            ans.append(tuple(c))
    return tuple(ans)

def typ(a):
    return tuple(sorted(map(len, cycles(a))))

def gf(a, b):
    r = 0
    while b:
        if b & 1:
            r ^= a
        a <<= 1
        if a & 8:
            a ^= 11
        b >>= 1
    return r

I = bytes(range(9))
gs = [
    bytes([x ^ 1 for x in range(8)] + [8]),
    bytes([gf(2, x) for x in range(8)] + [8]),
    bytes([8] + [next(y for y in range(1,8) if gf(x,y) == 1)
                 for x in range(1,8)] + [0]),
    bytes([gf(x,x) for x in range(8)] + [8])
]
M, stack = {I}, [I]
while stack:
    a = stack.pop()
    for b in gs:
        c = mul(a,b)
        if c not in M:
            M.add(c)
            stack.append(c)
assert len(M) == 1512
types = {typ(m) for m in M}

V = (0,1,2,3,4,8,12)
W = sorted(set(range(16)) - set(V))
K = set()
for a in permutations((1,2,3)):
    for b in permutations((1,2,3)):
        for swap in range(2):
            def k(x):
                i, j = (0,*a)[x % 4], (0,*b)[x // 4]
                return 4*i+j if swap else 4*j+i
            assert set(map(k,V)) == set(V)
            K.add(bytes(W.index(k(w)) for w in W))
assert len(K) == 72

def affine_extension(p):
    t = p[0]
    A = [p[i] ^ t for i in (1,2,4,8)]
    h = [t]
    for v in A:
        h += [x ^ v for x in h]
    return bytes(h)

# Generate T*T minus identity directly.  For this V, h is forced by p.
T = []
for i,j in combinations(range(16),2):
    a = bytearray(range(16))
    a[i],a[j] = a[j],a[i]
    T.append(bytes(a))
P = {mul(t,s) for t in T for s in T if t != s}
assert len(P) == 6580

bad = {}
for p in sorted(P):
    h = affine_extension(p)
    if len(set(h)) != 16 or any(h[v] != p[v] for v in V):
        continue
    n16 = mul(p,inv(h))
    n = bytes(W.index(n16[w]) for w in W)
    if typ(n) in types:
        bad.setdefault(n, []).append(p)
print("potential bad n by type:", sorted(Counter(map(typ,bad)).items()))

# Enumerate M\S9/K, with q taking projective labels to ranks in W.
# One p per row is an exact rejection certificate for every option in the row.
seen, hist = set(), Counter()
for tup in permutations(range(9)):
    q = bytes(tup)
    if q in seen:
        continue
    sz = len(seen)
    for k in K:
        qkt = table(mul(q,k))
        seen.update(m.translate(qkt) for m in M)
    size, rem = divmod(len(seen)-sz, len(M))
    assert not rem
    iq = inv(q)
    matches = {n: mul(mul(q,n),iq) for n in bad if mul(mul(q,n),iq) in M}
    hist[len(matches)] += size
    assert matches
    p,n = min(((p,n) for n in matches for p in bad[n]),
              key=lambda pair: (len(cycles(pair[0])), cycles(pair[0]), pair[1]))
    h = affine_extension(p)
    n16 = bytearray(range(16))
    for j,w in enumerate(W):
        n16[w] = W[n[j]]
    assert mul(bytes(n16),h) == p
    print("q", ''.join(map(str,q)), "options",size,
          "p",cycles(p), "m_on_projective_labels",cycles(matches[n]))
assert len(seen) == 362880 and sum(hist.values()) == 240
print("independent single-fiber rejection histogram:", sorted(hist.items()))
```
