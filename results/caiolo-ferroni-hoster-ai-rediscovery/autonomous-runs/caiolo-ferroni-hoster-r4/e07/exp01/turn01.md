```python
from math import comb, factorial, gcd
from collections import Counter
import numpy as np
import sympy as sp

def primitive(p):
    while p and not p[-1]:
        p.pop()
    if not p:
        return []
    g = gcd(*p)
    return [v // g for v in p]

def sturm(g):
    p = primitive(list(g))
    seq = [p]
    if len(p) > 1:
        seq.append(primitive([i*p[i] for i in range(1, len(p))]))
    while len(seq[-1]) > 1:
        a, b = seq[-2][:], seq[-1]
        while len(a) >= len(b):
            k = len(a) - len(b)
            c, m = a[-1] * (1 if b[-1] > 0 else -1), abs(b[-1])
            a = [m*v for v in a]
            for i, v in enumerate(b):
                a[k+i] -= c*v
            a = primitive(a)
        if not a:
            break
        seq.append([-v for v in a])
    if len(seq[-1]) > 1:
        t = sp.Symbol("t")
        sf = sp.Poly.from_list(list(reversed(g)), t, domain=sp.ZZ).sqf_part()
        return sturm([int(v) for v in sf.all_coeffs()[::-1]])
    def variations(vals):
        signs = [v > 0 for v in vals if v]
        return sum(a != b for a,b in zip(signs, signs[1:]))
    return (len(p)-1,
            variations(q[-1] * (-1)**(len(q)-1) for q in seq),
            variations(q[0] for q in seq))

def gamma(z, r, w):
    h = []
    for _ in range(r):
        h.append(z & ((1 << w)-1))
        z >>= w
    assert z == 0 and h == h[::-1] and h[0] > 0
    n = r-1
    g = []
    for j in range(n//2+1):
        g.append(h[j] - sum(v*comb(n-2*i,j-i) for i,v in enumerate(g)))
    assert min(g) >= 0
    while not g[-1]:
        g.pop()
    return tuple(g)

def run(name, q, cols, caps):
    # A packed integer H(B) uniquely encodes H: by Thm 4.9,
    # H(1) <= 2^N * (# maximal chains) <= 2^N N!.
    N, m = sum(caps), len(cols)
    w = N + factorial(N).bit_length() + 1
    B = 1 << w
    sh = tuple(c+1 for c in caps)
    L = int(np.prod(sh))
    masks = np.arange(1 << m, dtype=np.int32)
    annihilators = np.zeros(len(masks), dtype=np.int16)
    for u in range(1 << q):
        word = sum(1 << i for i,v in enumerate(cols) if (u & v).bit_count()%2)
        annihilators += ((masks & word) == 0)
    rank = np.array([q-(int(n).bit_length()-1) for n in annihilators], dtype=np.int8)
    pos = np.arange(L)
    sup = np.zeros(L, dtype=np.int32)
    size = np.zeros(L, dtype=np.int16)
    digits = []
    stride = L
    for i,c in enumerate(caps):
        stride //= c+1
        e = ((pos // stride) % (c+1)).astype(np.int16)
        digits.append(e)
        sup |= (e > 0).astype(np.int32) << i
        size += e
    rk = rank[sup]
    nu = size-rk
    cyclic = np.ones(L, dtype=bool)
    for i,e in enumerate(digits):
        cyclic &= (e != 1) | (rank[sup ^ (1 << i)] == rk)
    R = int(nu[-1])
    layers = [np.flatnonzero(cyclic & (nu == r)) for r in range(R+1)]
    acc = np.zeros(L, dtype=object)
    for r in range(1,R+1):
        # Incorporate both (-B)^r and the empty subvector.
        acc[layers[r]] = (-1)**(r+1)*((1 << (r*w))-1)

    print("BOX", name, "columns", cols, "caps", caps, "states", L, flush=True)
    stats = []
    for r in range(1,R+1):
        I = layers[r]
        h = acc[I] // (B-1)
        if r >= 9:
            J = rk[I] == q
            counts = Counter(h[J])
            rootdata = Counter()
            for z,cnt in counts.items():
                g = gamma(z,r,w)
                d,vm,v0 = sturm(g)
                rootdata[(len(g)-1,d,vm,v0)] += cnt
                if vm-v0 != d:
                    ind = int(I[J][np.flatnonzero(h[J] == z)[0]])
                    b = tuple(int(e[ind]) for e in digits)
                    print("DEFICIT", name, cols, b, "rank", r, "gamma", g,
                          "sqf degree/variations", (d,vm,v0), flush=True)
                    return False
            if counts:
                stats.append((r,sum(counts.values()),len(counts),dict(rootdata)))
            if I.size and I[-1] == L-1:
                g = gamma(h[-1],r,w)
                print("FULL gamma ascending", g, "Sturm", sturm(g), flush=True)
        if r == R or not len(I):
            continue
        a = np.zeros(L, dtype=object)
        a[I] = h
        grid = a.reshape(sh)
        # Coordinatewise binomial transform; descending writes preserve sources.
        for axis,c in enumerate(caps):
            t = grid.swapaxes(0,axis)
            for j in range(c,0,-1):
                for i in range(j):
                    f = comb(j,i)
                    t[j] += t[i] if f == 1 else f*t[i]
        for s in range(r+1,R+1):
            K = layers[s]
            k = s-r
            v = a[K]
            delta = (v << ((k+1)*w)) - v
            if k%2:
                acc[K] += delta
            else:
                acc[K] -= delta
    print("rank, labelled full-span cyclic vectors, distinct H, "
          "{(gamma degree,sqf degree,V(-inf),V(0)):count}", stats, flush=True)
    return True

pg = list(range(1,16))
# In the last box the row words 8, 16, 24 have overlapping supports:
# three columns of type 8, three of type 16, and two of type 24.
# Each is support-minimal since the first seven columns span their common kernel.
wing = [1,2,3,4,5,6,7,8,9,10,16,17,19,24,28]
for case in [
    ("PG(3,2) restrictions", 4, pg, [1]*15),
    ("PG(3,2) weighted line", 4, pg, [3,2,2]+[1]*12),
    ("intersecting corank-five circuits", 5, wing,
     [2,1,1,1,1,1,1,2,1,1,1,1,1,1,2]),
]:
    if not run(*case):
        break
```
