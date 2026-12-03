```python
from collections import defaultdict
from functools import lru_cache
from math import gcd
from fractions import Fraction

def pieces(start, length, loss, allow_split):
    left = length - loss
    if not left:
        yield ()
        return
    for trim in range(loss + 1):
        yield ((start + trim, left),)
    if allow_split:
        for gap in range(1, loss + 1):
            for trim in range(loss - gap + 1):
                for first in range(1, left):
                    yield ((start + trim, first),
                           (start + trim + first + gap, left - first))

def placements(n, a, g, b, r):
    # All placements of each translation class of D inside this fixed C.
    out = defaultdict(set)
    for u in range(max(0, r-b), min(r, a)+1):
        v = r-u
        for p in pieces(0, a, u, v == b):
            for q in pieces(a+g, b, v, u == a):
                runs = p+q
                if len(runs) == 1:
                    (x, length), = runs
                    out[length, 0, 0].add(x)
                elif len(runs) == 2:
                    (x, s), (y, t) = runs
                    k1, k2 = (s, y-x, t), (t, n+x-y, s)
                    if k1 <= k2:
                        out[k1].add(x)
                    if k2 <= k1:
                        out[k2].add(y)
    return out

@lru_cache(None)
def count(n, key, d):
    s, offset, t = key
    runs = [(0, s)] + ([(offset, t)] if t else [])
    events = defaultdict(int)
    active = 0
    for i in range(7):
        bit = 1 << i
        for x, length in runs:
            lo = (x+i*d) % n
            hi = (lo+length) % n
            if hi < lo:
                active ^= bit
            events[lo] ^= bit
            events[hi] ^= bit
    sizes = [0]*128
    prev = 0
    for x in sorted(events):
        sizes[active] += x-prev
        active ^= events[x]
        prev = x
    sizes[active] += n-prev
    # Superset sums turn sweep-bin lengths into intersection sizes.
    for j in range(7):
        bit = 1 << j
        for m in range(128):
            if not m & bit:
                sizes[m] += sizes[m | bit]
    return sum((1 if m.bit_count() & 1 else -1) << sizes[m]
               for m in range(1, 128))

def certificate(n, a, g, b, key, d, N):
    G = set(range(n))
    s, offset, t = key
    C = set(range(a)) | set(range(a+g, a+g+b))
    D = set(range(s)) | set(range(offset, offset+t))
    shift = lambda A, h: {(x+h) % n for x in A}
    T = [h for h in range(n) if shift(D, h) <= C]
    W = [shift(D, i*d) for i in range(7)]
    witnesses = [next(h for h in range(n) if W[0] | w <= shift(C, h)) for w in W]
    for i in range(7):
        for j in range(i, 7):
            assert W[i] | W[j] <= shift(C, i*d+witnesses[j-i])
    sums = [0]*8
    for m in range(1, 128):
        inter = set.intersection(*(W[i] for i in range(7) if m >> i & 1))
        sums[m.bit_count()] += 2**len(inter)
    assert sum((-1)**(j+1)*sums[j] for j in range(1,8)) == N
    print("WIN", dict(n=n, B=sorted(G-C), C=sorted(C), D=sorted(D), d=d,
                      T=T, witnesses_for_k_0_to_6=witnesses,
                      inclusion_exclusion_by_order=sums[1:], N=N,
                      benchmark=2**len(C)), flush=True)

def search(limit):
    passed = defaultdict(int)
    ties = defaultdict(int)
    best = {}
    runner = {}
    for n in range(4, limit+1):
        count.cache_clear()
        # By rotation and reflection put the shorter run first and the
        # shorter gap after it. D is normalized by translation only.
        for c in range(2, n-1):
            for a in range(1, c//2+1):
                b = c-a
                for g in range(1, (n-c)//2+1):
                    for r in (1, 2):
                        if r >= c:  # D empty has N=1
                            continue
                        for key, T in placements(n, a, g, b, r).items():
                            diff = {(u-v) % n for u in T for v in T}
                            for d in diff:
                                if not 1 <= d <= n//2:
                                    continue  # -d translates the whole family; d=0 cannot win
                                if not all(k*d % n in diff for k in range(2,7)):
                                    continue
                                s, off, t = key
                                period = n//2 if s == t and 2*off == n else n
                                k = min(7, period//gcd(period, d))
                                label = (r, k)
                                N = count(n, key, d)
                                den = 1 << c
                                passed[label] += 1
                                ties[label] += (N == den)
                                if N > den:
                                    certificate(n, a, g, b, key, d, N)
                                    return
                                obj = (n, a, g, b, key, d, N, den)
                                for book in (best, runner) if N < den else (best,):
                                    if label not in book or N*book[label][-1] > den*book[label][-2]:
                                        book[label] = obj
        if n % 10 == 0:
            print("finished n =", n, "cumulative passing =", sum(passed.values()), flush=True)
    for label in sorted(passed):
        obj = best[label]
        print("gap,distinct", label, "passing", passed[label], "ties", ties[label],
              "max", Fraction(obj[-2], obj[-1]), "example", obj)
        if label[1] == 7 and label in runner:
            obj = runner[label]
            print("best strictly below equality", Fraction(obj[-2], obj[-1]), obj)

assert count(7, (1, 0, 0), 1) == 8
assert placements(7, 1, 1, 2, 2)[1, 0, 0] == {0, 2, 3}
search(50)
```
