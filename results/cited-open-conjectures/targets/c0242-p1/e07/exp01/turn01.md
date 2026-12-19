```python
from bisect import bisect_right
from itertools import accumulate
from math import comb, isqrt
import numpy as np

LOW, HIGH = 8193, 16384
BIG = 65521

sieve = bytearray(b"\x01") * (BIG + 1)
sieve[:2] = b"\x00\x00"
for i in range(2, isqrt(BIG) + 1):
    if sieve[i]:
        sieve[i*i::i] = bytes((BIG - i*i)//i + 1)
primes = [p for p in range(3, HIGH + 2, 2) if sieve[p]]
assert sieve[BIG]

def tables(p):
    f = np.fromiter(accumulate(range(1, p), lambda a, b: a*b % p, initial=1),
                    dtype=np.int64, count=p)
    g = f[::-1].copy()
    g[::2] = p - g[::2]  # Wilson: 1/k! = (-1)^(k+1) (p-1-k)!
    return f, g

BF, BG = tables(BIG)

def column(m, k, row, p, f, g):
    x = m - 2*k
    a = int(f[row]) * int(g[k]) * int(g[row-k])
    if not (m & 1):
        a *= x
    a = (-a if k & 1 else a) % p
    return a, a*x*x % p

def extensions(ks, vs, cap, target, p):
    # Return all nonempty ordered subsequences with sum +v1-v2+... = target.
    t, u = target
    singles = {}
    pairs = {}
    for c, (a, b) in enumerate(vs):
        if (a, b) == target:
            yield (ks[c],)
        if cap >= 2:
            for i in singles.get(((t+a) % p, (u+b) % p), ()):
                yield (ks[i], ks[c])
        if cap >= 3:
            for i, j in pairs.get(((t-a) % p, (u-b) % p), ()):
                yield (ks[i], ks[j], ks[c])
        if cap >= 4:
            for d in range(c+1, len(ks)):
                h, l = vs[d]
                for i, j in pairs.get(((t-a+h) % p, (u-b+l) % p), ()):
                    yield (ks[i], ks[j], ks[c], ks[d])
        if cap >= 3:
            for i in range(c):
                h, l = vs[i]
                pairs.setdefault(((h-a) % p, (l-b) % p), []).append((i, c))
        singles.setdefault((a, b), []).append(c)

def certify(n, K):
    m = n - 1
    e = n % 2
    xs = [m-2*k for k in K]
    ws = [(-1)**((i+k) % 2) * comb(m, k) for i, k in enumerate(K)]
    if any(sum(w*x**r for w, x in zip(ws, xs)) for r in (e, e+2)):
        return
    jumps = sorted((*K, *(m-k for k in K)))
    intervals = [(a+1, b) for a, b in zip(jumps[::2], jumps[1::2])]
    N = n-3
    F = bytearray(n+1)
    for a, b in intervals:
        F[a:b+1] = bytes([1])*(b-a+1)
    assert F == F[::-1] and any(F) and not all(F)
    windows = [0]*4
    c = 1
    for j in range(N+1):
        for h in range(4):
            windows[h] += c*F[h+j]
        if j != N:
            c = -(c*(N-j)//(j+1))
    assert windows == [0]*4
    deficit = next(r for r in range(e, len(jumps), 2)
                   if sum(w*x**r for w, x in zip(ws, xs)))
    print("HIT", n, "half jumps", K, "support intervals", intervals,
          "windows", windows, "degree", n-deficit, "deficit", deficit, flush=True)
    raise SystemExit

def step(front, n, lo, hi, row, p, f, g, fresh, final=False):
    m = n-1
    ks = list(range(lo, hi+1))
    vs = [column(m, k, row, p, f, g) for k in ks]
    old = front.pop(n, ())
    keep = []
    def accept(K):
        if final:
            certify(n, K)
        elif len(K) < 4:
            keep.append(K)
        else:
            # There is no jump budget left. Test the complete tuple immediately.
            a = b = 0
            for i, k in enumerate(K):
                h, l = column(m, k, m, BIG, BF, BG)
                s = 1-2*(i % 2)
                a += s*h
                b += s*l
            if a % BIG == b % BIG == 0:
                certify(n, K)
    if fresh:
        for K in extensions(ks, vs, 4, (0, 0), p):
            accept(K)
    for K in old:
        a = b = 0
        for i, k in enumerate(K):
            h, l = column(m, k, row, p, f, g)
            s = 1-2*(i % 2)
            a += s*h
            b += s*l
        if a % p == b % p == 0:
            accept(K)
        s = 1 if len(K) % 2 else -1
        for tail in extensions(ks, vs, 4-len(K), (s*a % p, s*b % p), p):
            accept(K + tail)
    if keep:
        front[n] = keep

pair_indices = {}
def possible(ns, p, w, f, g):
    # Any zero alternating sum of length 1..4 implies two equal entries
    # among 0, the single columns, and the sums of two distinct columns.
    # This screen allows false positives; extensions() enforces ordering.
    d = (ns-1-p)[:, None]
    j = np.arange(w)
    k = d-j
    assert k.min() >= 0
    x = 2*j-d
    a = f[d] * g[j] % p * g[k] % p
    a = np.where((ns[:, None] & 1) != 0, a*x, a)
    a = np.where((k & 1) != 0, -a, a) % p
    b = a*x*x % p
    if w not in pair_indices:
        pair_indices[w] = np.triu_indices(w, 1)
    ii, jj = pair_indices[w]
    keys = np.empty((len(ns), 1+w+len(ii)), dtype=np.int32)
    keys[:, 0] = 0
    keys[:, 1:1+w] = a*p+b
    keys[:, 1+w:] = ((a[:, ii]+a[:, jj]) % p)*p + (b[:, ii]+b[:, jj]) % p
    keys.sort(axis=1)
    return (keys[:, 1:] == keys[:, :-1]).any(axis=1)

def run(start, end):
    sizes = [n for n in range(start, end+1) if not any(sieve[n-2:n+2])]
    ns = np.array(sizes, dtype=np.int64)
    front = {}
    q = HIGH+2
    for p in reversed(primes):
        if 2*p < start:
            break
        active = ns[(ns > p) & (ns <= 2*p)]
        if len(active):
            f, g = tables(p)
            w = q-p
            short = active[active < q]
            full = active[active >= q]
            for z in short:
                n = int(z)
                step(front, n, 0, n-1-p, n-1-p, p, f, g, True)
            for batch in range(0, len(full), 256):
                group = full[batch:batch+256]
                flags = possible(group, p, w, f, g)
                for z, flag in zip(group, flags):
                    n = int(z)
                    if flag or n in front:
                        step(front, n, n-q, n-1-p, n-1-p, p, f, g, flag)
        q = p
    for n in sizes:
        m = n-1
        last = primes[bisect_right(primes, m//2)]
        step(front, n, m-last+1, (m-1)//2, m, BIG, BF, BG, True, final=True)
    assert not front
    return len(sizes)

total = 0
for start in range(LOW, HIGH+1, 1024):
    end = min(start+1023, HIGH)
    count = run(start, end)
    total += count
    print("Exhausted", start, end, "sieved dimensions", count,
          "prime-bound dimensions", end-start+1-count, "jumps 2,4,6,8", flush=True)
print("COMPLETE", LOW, HIGH, "sieved", total, "prime-bound", HIGH-LOW+1-total)
```
