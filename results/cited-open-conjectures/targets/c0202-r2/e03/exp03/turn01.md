```python
from itertools import product
from math import isqrt
import numpy as np

def prime(n):
    return n >= 2 and all(n % p for p in range(2, isqrt(n) + 1))

def gray(r):
    return r ^ (r >> 1)

def rank(x, n):
    r = x
    shift = 1
    while shift < n:
        r = r ^ (r >> shift)
        shift *= 2
    return r

def canonical(w):
    return min(rank(int(w[i:] + w[:i], 2), len(w)) for i in range(len(w)))

def three_gap_ranks(A, d):
    ranks = set()
    for a in range(d + 1):
        for b in range(d - a + 1):
            for pairs in product(("01", "11"), repeat=d):
                w = A + "".join(pairs[:a]) + A + "".join(pairs[a:a+b]) + A + "".join(pairs[a+b:])
                ranks.add(canonical(w))
    return sorted(ranks)

def one_gap_ranks(A, f):
    # Enumerate physical B/T choices, not their conjectured rank order.
    n = len(A) + 2 + 2*f
    mask = (1 << n) - 1
    base = int(A + "01"*(f + 1), 2)
    result = np.empty(1 << f, dtype=np.uint64)
    for start in range(0, len(result), 16384):
        stop = min(start + 16384, len(result))
        ids = np.arange(start, stop, dtype=np.uint64)
        x = np.full(len(ids), base, dtype=np.uint64)
        for j in range(f):
            x |= ((ids >> j) & 1) << (2*j + 1)
        first = rank(x, n)
        best = first.copy()
        rot = x
        for _ in range(1, n):
            rot = ((rot << 1) & mask) | (rot >> (n - 1))
            np.minimum(best, rank(rot, n), out=best)
        if np.any(best != first):
            j = int(np.flatnonzero(best != first)[0])
            raise AssertionError(("nonminimal one-gap word", n, int(x[j]), int(first[j]), int(best[j])))
        result[start:stop] = best
    result.sort()
    return result

total = 0
for n in range(23, 62, 2):
    if not prime(n):
        continue
    for d in (1, 2):
        L, rem = divmod(n - 2*d, 3)
        if rem or L < 7 or L % 2 == 0:
            continue
        A, B, T = "0" + "1"*(L-1), "01", "11"
        f = (n-L)//2 - 1
        extra = three_gap_ranks(A, d)
        xy = [(B,T), (B,B), (T,B), (T,T)]
        predicted = ([A*3+B, A*3+T] if d == 1 else
                     [A*3+x+y for x,y in xy] + [A*2+x+A+y for x,y in xy])
        actual = [format(gray(r), f"0{n}b") for r in extra]
        assert actual == predicted, ("three-gap order", n, actual, predicted)
        sub = one_gap_ranks(A, f)
        assert int(sub[0]) == rank(int(A+B+T*f, 2), n)
        seq = np.concatenate((np.array(extra, dtype=np.uint64), sub))
        assert np.all(seq[1:] > seq[:-1]), ("duplicate or interleaved rank", n)
        delta = gray(seq[1:]) ^ gray(seq[:-1])
        bad = np.flatnonzero((delta == 0) | ((delta & (delta-1)) != 0))
        if len(bad):
            j = int(bad[0])
            raise AssertionError(("failed first-word edge", n, int(seq[j]), int(seq[j+1])))
        for t in range(f):
            stride = 1 << (t+1)
            r, s = sub[(1<<t)-1:-1:stride], sub[(1<<t)::stride]
            h = (4**t - 1)//3
            k = 2*t+1
            assert len(r) == len(s) == 1 << (f-t-1)
            assert np.all((r ^ s) == (1 << (k+1))-1) and np.all(s-r == 2*h+1), (n,t)
        r, s = extra[-1], int(sub[0])
        k = (r ^ s).bit_length()-1
        c = (s >> k) << k
        i, j = c-1-r, s-c
        assert k == L+1 and i == j == ((1 << (L+1))-1)//3
        total += len(seq)-1
        print(f"n={n} L={L} d={d} three={len(extra)} one={len(sub)} "
              f"edges={len(seq)-1} bridge=({r},{s}) k={k} i=j={i} "
              f"max_carry_offset={(4**(f-1)-1)//3}", flush=True)
print("All first-word edges passed; total =", total)
```
