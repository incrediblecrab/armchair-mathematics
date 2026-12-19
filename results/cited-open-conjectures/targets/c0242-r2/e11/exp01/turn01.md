```python
from math import comb
from functools import lru_cache
from time import monotonic
import numpy as np
from sympy import primerange

primes = list(map(int, primerange(2, 8257)))
rows = [n for n in range(8195, 8256, 2)
        if n + 1 - max(p for p in primes if p <= n + 1) >= 4]
print("prime-admissible odd rows:", rows, flush=True)

@lru_cache(None)
def factorials(p):
    top = min(p - 1, 4128)
    f = [1] * (top + 1)
    g = [1] * (top + 1)
    for k in range(1, top + 1):
        f[k] = f[k-1] * k % p
    g[top] = pow(f[top], -1, p)
    for k in range(top, 0, -1):
        g[k-1] = g[k] * k % p
    return np.array(f, dtype=np.int32), np.array(g, dtype=np.int32)

def subset_pairs(u, v, p):
    end = 1 << len(u)
    a = np.zeros(end, dtype=np.int64)
    b = np.zeros(end, dtype=np.int64)
    for i, (x, y) in enumerate(zip(u, v)):
        t = 1 << i
        a[t:2*t] = (a[:t] + x) % p
        b[t:2*t] = (b[:t] + y) % p
    return a, b

def extend(S, old, r, p, eps):
    # A set bit means s_k=-1. Since r>3, the all-plus prefix
    # contributes zero to both equations, so we sum just the set bits.
    f, g = factorials(p)
    w = g[:r+1].astype(np.int64) * g[r::-1] % p * int(f[r]) % p
    w[1::2] *= -1
    x = r - 2*np.arange(r+1, dtype=np.int64)
    u = (w*x if eps == 1 else w) % p
    v = u*x*x % p

    targets = {}
    for mask in S:
        a = b = 0
        if mask:
            z = np.frombuffer(mask.to_bytes((old+8)//8, "little"), dtype=np.uint8)
            bits = np.unpackbits(z, bitorder="little", count=old+1)
            a = -int(u[:old+1] @ bits) % p
            b = -int(v[:old+1] @ bits) % p
        targets.setdefault((a, b), []).append(mask)

    gap = r - old
    left = min(gap, 20, (gap + (len(targets)-1).bit_length())//2)
    lo, mid = old+1, old+1+left
    la, lb = subset_pairs(u[lo:mid], v[lo:mid], p)
    ra, rb = subset_pairs(u[mid:], v[mid:], p)
    keys = la*p + lb
    order = np.argsort(keys)
    table = np.append(keys[order], p*p)
    out = []
    for (a, b), prefixes in targets.items():
        wanted = ((a-ra) % p)*p + (b-rb) % p
        start = np.searchsorted(table, wanted)
        for t in np.flatnonzero(table[start] == wanted):
            stop = int(np.searchsorted(table, wanted[t], side="right"))
            high = int(t) << mid
            for i in range(int(start[t]), stop):
                extension = (int(order[i]) << lo) | high
                out.extend(m | extension for m in prefixes)
    assert 0 in out
    if eps == 1:
        assert sum(1 << k for k in range(1, r+1, 2)) in out
    return out

def certificate(n, eps, mask):
    h = n//2
    F = []
    for k in range(n+1):
        s = 1 - 2*((mask >> min(k, n-k)) & 1)
        if k > h:
            s *= eps
        F.append((s+1)//2)
    assert min(F) == 0 and max(F) == 1
    signed = []
    c = 1
    for k in range(n+1):
        if F[k]:
            signed.append((k, (-1 if k & 1 else 1)*c))
        c = c*(n-k)//(k+1)
    moments = []
    for j in range(n+1):
        moments.append(sum(w*k**j for k, w in signed))
        if moments[-1]:
            break
    deficit = len(moments)-1
    assert deficit >= 4
    print("HIT:", {"n": n, "eps": eps, "negative_left_mask_hex": hex(mask),
                   "ordinary_F_moments": moments, "degree": n-deficit}, flush=True)

def finish(n, eps, S, old):
    h = n//2
    j = int(eps == 1)
    u, v = [], []
    c = 1
    for k in range(h+1):
        x = n-2*k
        a = (-c if k & 1 else c) * x**j
        u.append(a)
        v.append(a*x*x)
        c = c*(n-k)//(k+1)
    # The other two centered F-moments are identically zero by reflection.
    # These two equal the signed half-sums: reflection doubles each sign
    # moment, then converting signs to F divides it by two.
    base_a, base_b = sum(u), sum(v)
    tested = first_zero = hits = constants = 0
    for prefix in S:
        a, b = base_a, base_b
        z = prefix
        while z:
            bit = z & -z
            k = bit.bit_length()-1
            a -= 2*u[k]
            b -= 2*v[k]
            z ^= bit
        tail = 0
        for t in range(1 << (h-old)):
            if t:
                bit = t & -t
                tail ^= bit
                k = old + bit.bit_length()
                change = -2 if tail & bit else 2
                a += change*u[k]
                b += change*v[k]
            if eps == 1 and not (tail or prefix):
                assert a == b == 0
                constants += 1
                continue
            tested += 1
            if a == 0:
                first_zero += 1
                if b == 0:
                    hits += 1
                    certificate(n, eps, prefix | (tail << (old+1)))
    assert tested + constants == len(S) << (h-old)
    assert constants == int(eps == 1)
    return tested, first_zero, hits, constants

def search(n, eps):
    S, old, peak, trace = [0], 0, 1, []
    ps = [p for p in reversed(primes) if n//2 < p <= n]
    for i, p in enumerate(ps):
        r = n-p
        assert 3 < r < p and r <= n//2
        S = extend(S, old, r, p, eps)
        peak = max(peak, len(S))
        if i < 5:
            trace.append((p, len(S)))
        old = r
    counts = finish(n, eps, S, old)
    print("DONE n eps primes peak last_prefixes tail_bits "
          "nonconstant_tested first_moment_zero four_zero constants:",
          n, eps, len(ps), peak, len(S), n//2-old, *counts, flush=True)
    if n == 8195:
        print("first five (prime, surviving prefixes):", trace, flush=True)

start_time = monotonic()
for n in rows:
    if monotonic()-start_time > 235:
        print("Next unstarted row:", n, flush=True)
        break
    for eps in (1, -1):
        search(n, eps)
else:
    print("ALL REQUESTED ROWS EXHAUSTED", flush=True)
```
