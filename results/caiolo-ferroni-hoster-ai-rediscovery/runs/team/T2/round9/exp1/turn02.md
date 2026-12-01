```python
from collections import Counter
from functools import cache
from itertools import combinations, product

def mul(a, b):
    c = 0
    while b:
        if b & 1:
            c ^= a
        b >>= 1
        a <<= 1
        if a & 16:
            a ^= 0b10011
    return c

def power(a, n):
    x = 1
    for _ in range(n):
        x = mul(x, a)
    return x

E = {s: tuple(a for a in range(16) if power(a, s) == a) for s in (2, 4, 16)}
assert all(len(v) == s for s, v in E.items())

@cache
def scale(row, f):
    v = 0
    for i in range((row.bit_length() + 3)//4):
        v |= mul((row >> (4*i)) & 15, f) << (4*i)
    return v

def spaces(s, n):
    # Rightmost-pivot echelon forms, enumerated only in individual components.
    for d in range(n+1):
        for piv in combinations(range(n), d):
            slots = [(h, i) for h, p in enumerate(piv) for i in range(p) if i not in piv]
            for entries in product(E[s], repeat=len(slots)):
                rows = [1 << (4*p) for p in piv]
                for (h, i), v in zip(slots, entries):
                    rows[h] |= v << (4*i)
                vs = [0]
                for row in rows:
                    vs = [x ^ scale(row, f) for f in E[s] for x in vs]
                yield d, frozenset(vs)

@cache
def coordinate_space(s, positions):
    return frozenset(sum(v << (4*i) for v, i in zip(vec, positions))
                     for vec in product(E[s], repeat=len(positions)))

@cache
def trace(s, n, t, k):
    # Count subspaces with each particular standard-prefix trace, not just its dimension.
    prefixes = {coordinate_space(t, tuple(range(h))): h for h in range(k+1)}
    W = coordinate_space(t, tuple(range(k)))
    out = Counter()
    for d, V in spaces(s, n):
        h = prefixes.get(V & W)
        if h is not None:
            out[d,h] += 1
    return out

@cache
def middle(q, a, k, b, e):
    # Coordinates in A adapted to K and the binary trace W.
    assert k + b - e <= a
    K = coordinate_space(q, tuple(range(k)))
    W = coordinate_space(2, tuple(range(e)) + tuple(range(k, k+b-e)))
    qdim = {q**h:h for h in range(a+1)}
    out = Counter()
    for d, V in spaces(q, a):
        K1, W1 = V & K, V & W
        out[d, qdim[len(K1)], len(W1).bit_length()-1,
            len(W1 & K1).bit_length()-1] += 1
    return out

def rank(T):
    a,k,b,e,l,j = T
    return a-k+l+j

def check(q, Q, reference):
    top = (5,3,5,3,3,2)
    @cache
    def children(T):
        a,k,b,e,l,j = T
        out = Counter()
        for (A,K,B,I), m in middle(q,a,k,b,e).items():
            for (L,K1), n in trace(Q,l,q,k).items():
                if K1 != K:
                    continue
                for (C,B1), v in trace(2,b+j,2,b).items():
                    if B1 == B:
                        out[A,K,B,I,L,C-B] += m*n*v
        assert out.pop(T) == 1
        return out

    @cache
    def flags(T, mask):
        if not mask:
            return 1
        h = mask.bit_length()
        return sum(n*flags(U, mask^(1<<(h-1))) for U,n in children(T).items()
                   if rank(U) == h)

    f = [flags(top, m) for m in range(64)]
    g = [0]*4
    for s in range(32):
        if s & (s << 1):
            continue
        t = 63 ^ s
        g[s.bit_count()] += sum((-1)**((t^m).bit_count()) * f[m]
                                for m in range(64) if (m & t) == m)
    assert tuple(g) == reference
    signs = (sum(c*(-1)**i for i,c in enumerate(g)),
             sum(c*(-1)**i*4**(3-i) for i,c in enumerate(g)), g[0])
    print((q,Q), 'points, full flags:', f[1], f[63],
          'g(-1), 64g(-1/4), g(0):', signs, flush=True)
    assert signs[0] > 0 > signs[1] and signs[2] > 0 and g[3] > 0

for q,Q,g in [
    (2,4,(16777216,200919040,291339136,34784640)),
    (2,16,(1073741824,16698056704,29629662976,4157781840)),
    (4,4,(2147483648,18945990656,19441284224,1782710400)),
    (4,16,(137438953472,2376562835456,3883387887104,405724529856)),
]:
    check(q,Q,g)
```
