```python
import time
from collections import Counter

# F4 = F2[w]/(w^2+w+1), w=2. A polynomial is packed in base 4, low degree first.
E = ((1 << 256) - 1) // 3
def times_w(f):
    a, b = f & E, (f >> 1) & E
    return b | ((a ^ b) << 1)
def scale(f, h):
    if h < 2:
        return f if h else 0
    return times_w(f) ^ (f if h == 3 else 0)
def deg(f):
    return (f.bit_length() - 1) // 2
def lc(f):
    return f >> (2 * deg(f))
def monic(f):
    return scale(f, (0, 1, 3, 2)[lc(f)])
def reducer(f):
    f = monic(f)
    t = times_w(f)
    return 2 * deg(f), (0, f, t, t ^ f)
def rem(f, red):
    m, tab = red
    while f:
        d = 2 * deg(f)
        if d < m:
            break
        f ^= tab[f >> d] << (d - m)
    return f
def divmod_monic(f, g):
    m, tab = reducer(g)
    q = 0
    while f:
        d = 2 * deg(f)
        if d < m:
            break
        h = f >> d
        q |= h << (d - m)
        f ^= tab[h] << (d - m)
    return q, f
def gcd(a, b):
    while b:
        a, b = b, rem(a, reducer(b))
    return monic(a)
def product(a, b):
    t = times_w(a)
    tab = (0, a, t, t ^ a)
    v = j = 0
    while b:
        v ^= tab[b & 3] << j
        b >>= 2
        j += 2
    return v
sq8 = tuple(sum((0,1,3,2)[(v >> (2*j)) & 3] << (4*j) for j in range(4))
            for v in range(256))
def square(f):
    v = 0
    for x in f.to_bytes((f.bit_length()+7)//8, "big"):
        v = (v << 16) | sq8[x]
    return v

def split_block(f, d):
    if deg(f) == d:
        yield f
        return
    if d == 1:
        for a in range(4):
            if rem(f, reducer(4+a)) == 0:
                yield 4+a
        return
    # The absolute traces of an F2-basis distinguish the CRT factors.
    red = reducer(f)
    for j in range(2 * deg(f)):
        v = t = 1 << j
        for _ in range(1, 2*d):
            v = rem(square(v), red)
            t ^= v
        g = gcd(f, t)
        if g != 1 and g != f:
            h, rr = divmod_monic(f, g)
            assert rr == 0
            yield from split_block(g, d)
            yield from split_block(h, d)
            return
    raise AssertionError("unsplit squarefree block")

def factors(f):
    f = monic(f)
    w, d = 4, 1  # w = s^(4^(d-1)) mod f
    while 2*d <= deg(f):
        red = reducer(f)
        w = rem(square(rem(square(w), red)), red)
        block = gcd(f, w ^ 4)
        if block != 1:
            for g in split_block(block, d):
                while True:
                    h, rr = divmod_monic(f, g)
                    if rr:
                        break
                    yield g
                    f = h
            if f == 1:
                return
            w = rem(w, reducer(f))
        d += 1
    if f != 1:
        yield f

def divisors(f, r):
    fs = Counter(factors(f))
    if any(deg(g) > r for g in fs):
        return
    ds = [1]
    for g, count in fs.items():
        new = []
        for b in ds:
            for _ in range(count):
                if deg(b) + deg(g) > r:
                    break
                b = product(b, g)
                new.append(b)
        ds.extend(new)
    yield from (b for b in ds if deg(b) == r)

# Compare the divisor generator with trial division on every monic quartic.
for f in range(4**4, 2*4**4):
    assert sorted(divisors(f, 2)) == [g for g in range(16, 32)
                                      if not divmod_monic(f, g)[1]]

r, n, k = 10, 21, 38
def entries(c, D, B, C):
    A = (c << (2*r)) ^ D
    # (f,b,g,j) represents [[f,z*b],[z*g,j]], over s=z^2.
    return (1 ^ (A << (2*r+2)), B << (2*r), C << (2*r),
            1 ^ (D << (2*r+2)))
def peel(T):
    f, b, g, j = T
    out = []
    inv = (0, 1, 3, 2)
    for d in range(n, 0, -1):
        if deg(f) != d or deg(g) != d-1:
            return
        u = scale(lc(f), inv[lc(g)])
        f ^= scale(g, u) << 2
        b ^= scale(j, u)
        if deg(f) != d-1:
            return
        v = scale(lc(g), inv[lc(f)])
        g ^= scale(f, v)
        j ^= scale(b, v) << 2
        out.extend((u, v))
    if (f, b, g, j) == (1, 0, 0, 1):
        return out

def replay(word, T):
    L, R = [0]*(k+1), [0]*(k+1)
    f, b, g, j = 1, 0, 0, 1
    verts, residuals, chain_checks = set(), 0, 0
    for t, h in enumerate(word):
        side = t % 2
        X, Y = (R, L) if side else (L, R)
        assert h
        X[0] ^= h
        for i in range(2, k+1):
            rhs = scale(L[i-2], R[0]) if i % 4 >= 2 else scale(R[i-2], L[0])
            X[i] = rhs ^ Y[i]
            if side == 0 and i == 2:
                L[1] = L[2]
        assert L[1] == L[2] and R[1] == 0
        for i in range(2, k+1):
            rhs = scale(L[i-2], R[0]) if i % 4 >= 2 else scale(R[i-2], L[0])
            assert L[i] ^ R[i] == rhs
            residuals += 1
        verts.add((side, tuple(X)))
        if side:
            f ^= scale(b, h) << 2
            g ^= scale(j, h)
        else:
            b ^= scale(f, h)
            j ^= scale(g, h) << 2
        for d in range(1, n):
            a = (L if d % 2 else R)[2*d-2]
            e = R[0] if d == 1 else (R if d % 2 else L)[2*d-3]
            shift = 2*(d//2)
            assert a == (((b if d % 2 else f) >> shift) & 3)
            assert e == (((g if d % 2 else j) >> shift) & 3)
            chain_checks += 2
    assert (f,b,g,j) == T and not any(L+R) and len(verts) == 2*n
    return residuals, chain_checks, len(verts)

def coeffs(f):
    return [(f >> (2*i)) & 3 for i in range(deg(f)+1)]

def search(start=0, seconds=250):
    total = 9*4**(r-1)
    count = 0
    tic = time.monotonic()
    for ix in range(start, total):
        # 7919 is coprime to total, so this permutes all (c,D).
        a = (2026 + 7919*ix) % total
        c, D = 1+a%3, ((1+(a//3)%3) << (2*r-2)) | (a//9)
        F = c ^ (scale(D,c) << (2*r+2)) ^ (square(D) << 2)
        for B in divisors(F, r):
            C, rr = divmod_monic(F, B)
            assert rr == 0 and product(B,C) == F
            count += 1
            T = entries(c,D,B,C)
            word = peel(T)
            if word is not None:
                checks = replay(word, T)
                print("WITNESS (38,4); index", ix, "pairs this run", ix-start+1,
                      "divisors peeled", count, "\nc,D,B,C ascending:",
                      c, coeffs(D), coeffs(B), coeffs(C), "\nword:", word,
                      "\nzero (1) residuals, chain checks, distinct vertices:", checks,
                      flush=True)
                return
        if ix % 256 == 255 and time.monotonic()-tic > seconds:
            print("PARTIAL (38,4); range", (start,ix+1), "of", total,
                  "divisors peeled", count, "next index", ix+1, flush=True)
            return
    print("EXHAUSTED range", (start,total), "divisors peeled", count, flush=True)

search()
```
