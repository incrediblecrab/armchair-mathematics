```python
from math import comb
from time import monotonic
import numpy as np
from sympy import primerange

n, N = 8194, 8191
primes = list(reversed(list(primerange(4099, N + 1))))
print("First gaps >= 22:", [(a, b, a-b) for a, b in zip(primes, primes[1:]) if a-b >= 22][:12])

# Bit i of L is F(i); bit i of R is F(n-i). These are independent masks.
states = [(L, int(f"{L:04b}"[::-1], 2)) for L in range(0, 16, 2)]
old, d = N, 4
print("prime, bits per endpoint, normalized endpoint assignments:", old, d, len(states), flush=True)

W = [1]
for j in range(N):
    W.append(-W[-1] * (N-j) // (j+1))

def subsets(cols, p):
    s = np.empty((1 << len(cols), 4), dtype=np.int32)
    s[0] = 0
    for i, v in enumerate(cols):
        m = 1 << i
        s[m:2*m] = s[:m] + v
    s %= p
    return s

def pack(v):
    u = v[:, 0].astype(np.int64)
    for h in range(1, 4):
        u <<= 13
        u |= v[:, h]
    return u

def chunk_tables(cols, p):
    return [subsets(cols[i:i+8], p) for i in range(0, len(cols), 8)]

def contribution(mask, tables):
    s = np.zeros(4, dtype=np.int32)
    for t in tables:
        if not mask:
            break
        s += t[mask & 255]
        mask >>= 8
    return s

start = monotonic()
for p in primes[1:]:
    g, r, D = old-p, N-p, n-p+1
    assert D == d+g and 2*D <= n+1
    if g > 20:
        print("Next gap:", old, p, g, "masks per strip:", 1 << g, flush=True)
        break

    b = [((-1)**j * comb(r, j)) % p for j in range(r+1)]
    def coeff(j):
        return b[j] if 0 <= j <= r else 0
    assert all(w % p == (coeff(j) - coeff(j-p)) % p for j, w in enumerate(W))
    A = np.array([[coeff(i-h) for h in range(4)] for i in range(D)], dtype=np.int32)
    B = np.array([[coeff(n-i-p-h) for h in range(4)] for i in range(D)], dtype=np.int32)
    ta, tb = chunk_tables(A[:d], p), chunk_tables(B[:d], p)
    groups = {}
    for L, R in states:
        target = tuple(map(int, (contribution(R, tb) - contribution(L, ta)) % p))
        groups.setdefault(target, []).append((L, R))

    probes = len(groups) << g
    if probes > 60_000_000 or monotonic()-start > 215:
        print("Next join:", p, "gap:", g, "targets:", len(groups), "right-mask probes:", probes, flush=True)
        break

    left = pack(subsets(A[d:], p))
    order = np.argsort(left, kind="stable")
    keys = np.append(left[order], np.int64(1 << 60))
    right = subsets(B[d:], p)
    out = []
    for target, parents in groups.items():
        wanted = pack((right + np.array(target, dtype=np.int32)) % p)
        lo = keys.searchsorted(wanted)
        for j in np.flatnonzero(keys[lo] == wanted):
            stop = int(keys.searchsorted(wanted[j], side="right"))
            rbits = int(j) << d
            for i in order[lo[j]:stop]:
                lbits = int(i) << d
                out.extend((L | lbits, R | rbits) for L, R in parents)
    assert (0, 0) in out
    states, old, d = out, p, D
    print("stage:", p, D, len(states), "targets:", len(groups), "probes:", probes, flush=True)

print("Last complete:", old, "survivors:", len(states), "exposed:", (0, d-1), (n+1-d, n))
if len(states) <= 16:
    print("Endpoint masks (hex, outside-in):", [(hex(L), hex(R)) for L, R in states])
if old == 4099:
    middle = list(range(d, n+1-d))
    assert middle == [4096, 4097, 4098]
    checked = hits = 0
    for L, R in states:
        exterior = [i for i in range(d) if L >> i & 1] + [n-i for i in range(d) if R >> i & 1]
        for mask in range(8):
            support = exterior + [k for j, k in enumerate(middle) if mask >> j & 1]
            S = tuple(sum(W[k-h] for k in support if 0 <= k-h <= N) for h in range(4))
            checked += 1
            if support and S == (0, 0, 0, 0):
                hits += 1
                print("COUNTEREXAMPLE:", n, sorted(support), S)
    print("Integer completions:", checked, "nonconstant hits:", hits)
```
