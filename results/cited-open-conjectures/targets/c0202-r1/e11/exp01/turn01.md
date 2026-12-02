```python
from collections import Counter
import hashlib
import numpy as np

def gray(t):
    return t ^ (t >> 1)

def rank(x):
    for s in (1, 2, 4, 8, 16, 32):
        x ^= x >> s
    return x

def orbit(x, n):
    mask = (1 << n) - 1
    y = x
    while True:
        yield y
        y = ((y << 1) & mask) | (y >> (n - 1))
        if y == x:
            break

def repeat(x, p, k):
    return x * (((1 << (p*k)) - 1) // ((1 << p) - 1))

# Each row is (first rank, first word, maximum rank, maximum word, least period).
def enumerate_rows(n):
    seen = bytearray(1 << n)
    rows = []
    for t in range(1 << n):
        w = gray(t)
        if seen[w]:
            continue
        rots = list(orbit(w, n))
        ranks = [rank(y) for y in rots]
        assert min(ranks) == t
        for y in rots:
            seen[y] = 1
        h = max(ranks)
        rows.append((t, w, h, gray(h), len(rots)))
    return rows

oddroots = {}
totals = Counter()
print("n, necklaces including constants, paired internal steps, "
      "internal paired failures by distance, terminal displayed distance")
for n in range(1, 21):
    rows = enumerate_rows(n)
    index = {row[3]: i for i, row in enumerate(rows)}
    mask = (1 << n) - 1
    for i, (t, w, h, X, period) in enumerate(rows):
        if i:
            assert w & 1 and h == mask - (t >> 1), (n, t, w, h)
            assert X == ((1 << (n-1)) | (w >> 1))
            if i > 1:
                assert rows[i-1][2] > h

        even_border = False
        for b in range(1, n):
            prefix = X >> (n-b)
            if prefix == (X & ((1 << b)-1)) and prefix.bit_count() % 2 == 0:
                even_border = True
                assert (((X << b) & mask) | (X >> (n-b))) == X, (n, X, b)
                totals["even-border witnesses"] += 1
        if not even_border:
            assert X ^ 1 in index, ("flip lemma", n, X)
            totals["flip lemma cases"] += 1

    oddroots[n] = [X for _, _, _, X, p in rows if p == n and X.bit_count() % 2]
    predictions = {}
    for p in range(2, n+1):  # p=1 gives 1^n -> 0^n only in maximum order
        if n % p:
            continue
        k = n // p
        for O in oddroots[p]:
            E = O ^ 1
            X, Y = repeat(O, p, k), repeat(E, p, k)
            assert rank(O) == rank(E) + 1
            assert X in index and Y in index and index[Y] == index[X]+1, (
                "converse or consecutiveness", n, p, k, O, E, X, Y)
            assert X not in predictions
            predictions[X] = (Y, p, k)

    hist = Counter()
    paired_internal = 0
    assert (rows[0][1] ^ rows[1][1]).bit_count() == 1
    for i in range(1, len(rows)-1):
        a, u, _, X, px = rows[i]
        b, v, _, Y, py = rows[i+1]
        d = (u ^ v).bit_count()
        terminal = i+1 == len(rows)-1
        assert (X in predictions) == (v.bit_count() % 2 == 0), (n, a, b)
        if X in predictions:
            # Recover the shortest even repeating block independently from Y.
            root = Y >> (n-py)
            p = py * (2 if root.bit_count() % 2 else 1)
            k = n // p
            E = Y >> (n-p)
            assert n == p*k and repeat(E, p, k) == Y
            assert predictions[X] == (Y, p, k) and repeat(E ^ 1, p, k) == X
            dm = min((u ^ z).bit_count() for z in orbit(v, n))
            assert d == dm == abs(u.bit_count()-v.bit_count()) == k, (n,a,b,d,dm,k)
            if not terminal:
                paired_internal += 1
                if k > 1:
                    hist[k] += 1
            totals["paired steps including terminal"] += 1
        else:
            assert u.bit_count() % 2 == 0 and v.bit_count() % 2 == 1
            if not terminal:
                assert (b-a) % 4 == 3, (n, a, b)
                assert px == n or (X >> (n-px)).bit_count() % 2 == 0
                totals["remaining internal steps"] += 1
            totals["remaining displayed failures"] += int(d != 1)
    print(n, len(rows), paired_internal, dict(sorted(hist.items())),
          (rows[-2][1] ^ rows[-1][1]).bit_count())
print("exhaustive totals:", dict(totals))

# Independent empty-gap certificate in the paper's MINIMUM order.
# Count labeled circular words all of whose rotations have rank >= rank(bound).
# A smaller rotation first disagrees where the bound's prefix parity is 1.
# Forbid the corresponding flipped prefixes at every cyclic starting position.
def count_min_ge(bound, n):
    s = format(bound, f"0{n}b")
    parities = format(rank(bound), f"0{n}b")
    forbidden = tuple(s[:j] + str(1-int(s[j])) for j in range(n)
                      if parities[j] == "1")
    prefixes = [s[:i] for i in range(n)]
    T = np.zeros((n, n), dtype=np.int64)
    for i, pre in enumerate(prefixes):
        for bit in "01":
            z = pre + bit
            if z.endswith(forbidden):
                continue
            j = min(len(z), n-1)
            while not z.endswith(prefixes[j]):
                j -= 1
            T[i,j] += 1
    # After n symbols the longest matching proper prefix is independent
    # of the initial state, so every accepted labeled word closes uniquely.
    return int(np.trace(np.linalg.matrix_power(T, n)))

for n in range(1, 9):
    rs = enumerate_rows(n)
    count = 0
    for _, w, _, _, p in reversed(rs):
        count += p
        assert count_min_ge(w, n) == count, ("cyclic count control", n, w)

n = 39
certs = []
hist = Counter()
for p in (3, 13):  # all proper divisors other than 1; p=1 produces constants
    k = n // p
    for O in oddroots[p]:
        E = O ^ 1
        X, Y = repeat(O,p,k), repeat(E,p,k)
        rx, ry = list(orbit(X,n)), list(orbit(Y,n))
        assert max(map(rank,rx)) == rank(X) and max(map(rank,ry)) == rank(Y)
        a, b = min(map(rank,rx)), min(map(rank,ry))
        u, v = gray(a), gray(b)
        assert a < b and len(rx) == p
        ca, cb = count_min_ge(u,n), count_min_ge(v,n)
        # [a,b) contains exactly the p rotations of the predecessor.
        assert ca-cb == p, ("interior occupied", n, p, O, a, b, ca, cb)
        d = (u ^ v).bit_count()
        dm = min((u ^ z).bit_count() for z in ry)
        assert d == dm == abs(u.bit_count()-v.bit_count()) == k
        hist[p,k,d,dm] += 1
        certs.append((a,b,p,k,O,E,ca,cb))
certs.sort()
assert all(l[1] <= r[0] for l,r in zip(certs,certs[1:]))
raw = "".join(",".join(map(str,row))+"\n" for row in certs).encode("ascii")
print("39 certified histogram (root length,k,displayed,min rotational):", dict(hist))
print("39 distinct predecessor count:", len({row[0] for row in certs}))
print("39 certificate fields: a,b,p,k,O,E,count_min_ge(a),count_min_ge(b)")
print("first:", certs[0])
print("period-3:", next(row for row in certs if row[2] == 3))
print("39 SHA256 of sorted decimal CSV, LF, no header:", hashlib.sha256(raw).hexdigest())
```
