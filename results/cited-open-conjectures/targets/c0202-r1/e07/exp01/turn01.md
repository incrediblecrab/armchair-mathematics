```python
from math import gcd

def gray(t):
    return t ^ (t >> 1)

def rank(x):
    r = 0
    while x:
        r ^= x
        x >>= 1
    return r

def rot(x, s, n):
    return ((x << s) & ((1 << n) - 1)) | (x >> (n - s))

def scan(n):
    mask = (1 << n) - 1
    seen = bytearray(1 << n)
    first, last = {}, {}
    count = 0
    # Every nonconstant necklace has a rotation starting with zero.
    for t in range(1, 1 << (n - 1)):
        x = gray(t)
        if seen[x]:
            continue
        count += 1
        k = t.bit_length()
        first.setdefault(k, t)
        last[k] = t
        y = x
        while not seen[y]:
            seen[y] = 1
            y = ((y << 1) & mask) | (y >> (n - 1))
    assert count == sum(1 << gcd(n, s) for s in range(n)) // n - 2
    return first, last, count

tested = [0, 0]
total_necklaces = 0
largest = [None, None]
for n in range(6, 25):
    first, last, count = scan(n)
    total_necklaces += count
    for d in range(3, n // 2 + 1):
        q, u = divmod(n, d)
        T = 1 << d
        C = 1 << (n - d + 1)
        a = max(t for t in last.values() if t < C)
        b = min(t for t in first.values() if t >= C)
        x, y = gray(a), gray(b)
        A, B = "0" * (d - 1) + "1", "0" * (d - 2) + "11"
        H = "0" * (u - 1) + "1" if u else ""
        X = int(A + B * (q - 1) + H if u else A * q, 2)
        Y = int(B * q + H, 2)
        L, R = C - 1 - a, b - C
        ds = [(x ^ rot(y, s, n)).bit_count() for s in range(n)]
        p = next(s for s in range(1, n + 1) if rot(x, s, n) == x)
        root_weight = (x >> (n - p)).bit_count()
        if u:
            profile_ok = L == R == (1 << (u + 1)) * ((T**(q - 1) - 1) // (T - 1)) + 1
        else:
            profile_ok = (a, b) == (2 * T**q // (T + 1), 2 * (T**q - 1) // (T - 1))
        record = (n, d, q, u, C, a, b, L, R, ds[0], min(ds), p, root_weight)
        if not (x == X and y == Y and profile_ok
                and ds[0] == min(ds) == (1 if u else q)
                and (p == n if u else (p, root_weight) == (d, 1))):
            print("MISMATCH (n,d,q,u,C,a,b,L,R,displayed,minrot,period,rootweight)", record)
            print("actual words", format(x, f"0{n}b"), format(y, f"0{n}b"))
            print("predicted ranks", rank(X), rank(Y), "all rotational distances", ds)
            raise SystemExit
        i = int(u != 0)
        tested[i] += 1
        if largest[i] is None or b - a > largest[i][0]:
            largest[i] = (b - a, record)
        if (n, d) in {(6, 3), (7, 3)}:
            witnesses = []
            for t in range(a + 1, b):
                r, s = min((rank(rot(gray(t), s, n)), s) for s in range(n))
                assert r < t
                witnesses.append((t, s, r))
            print("small certificate", record, "interior (t,left_shift,lower_rank)", witnesses)
print("complete BRGC scans n=6..24; nonconstant necklaces:", total_necklaces)
print("verified cuts (u=0,u>0):", tested)
print("largest gap in each class (gap,record):", largest)
```
