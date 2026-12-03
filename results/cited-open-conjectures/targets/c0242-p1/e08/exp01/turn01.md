```python
from bisect import bisect_right
from collections import defaultdict
from hashlib import sha256
from math import comb, gcd, isqrt
from time import monotonic
import numpy as np

LOW, HIGH = 8194, 16384
prime = bytearray(b"\1") * (HIGH + 2)
prime[:2] = b"\0\0"
for i in range(2, isqrt(HIGH + 1) + 1):
    if prime[i]:
        prime[i*i::i] = bytes(len(prime[i*i::i]))
P = [i for i, v in enumerate(prime) if v]
eligible = [n for n in range(LOW, HIGH + 1, 2) if not any(prime[n-2:n+2])]
print("even dimensions:", (HIGH-LOW)//2 + 1, "requiring search:", len(eligible),
      "prime-bound exclusions:", (HIGH-LOW)//2 + 1 - len(eligible), flush=True)

M = (1 << 32) - 1
inverses = {}
deadline = monotonic() + 260

class Budget(Exception):
    pass

class FrontierLimit(Exception):
    pass

def clock():
    if monotonic() >= deadline:
        raise Budget

def row(p, d, length):
    inv = inverses.setdefault(p, [0, 1])
    for j in range(len(inv), length):
        inv.append(-(p//j) * inv[p % j] % p)
    # Reverse the signed row. Its common factor (-1)^d is immaterial.
    w, out = 1, []
    for j in range(length):
        out.append(w + ((w * (d-2*j)**2 % p) << 32))
        if j+1 < length:
            w = w * (j-d) * inv[j+1] % p
    return out[::-1]

def subsets(w):
    a = [0]
    for v in w:
        a += [x+v for x in a]
    return a

def arrsub(w):
    a = np.empty(1 << len(w), dtype=np.int64)
    a[0] = 0
    for j, v in enumerate(w):
        h = 1 << j
        np.add(a[:h], v, out=a[h:2*h])
    return a

def dotbits(mask, w):
    z = 0
    while mask:
        bit = mask & -mask
        z += w[bit.bit_length()-1]
        mask ^= bit
    return z

def key(z, p, sign):
    return (((sign*(z >> 32)) % p) << 14) + (sign*(z & M)) % p

def extend(front, w, old, p):
    g = len(w)-old
    right = min(21, g, (g + (len(front)-1).bit_length()+1)//2)
    left = g-right
    split = old+left
    if g <= 14 and len(front) <= 16:
        table = defaultdict(list)
        for j, v in enumerate(subsets(w[split:])):
            table[key(v, p, 1)].append(j)
        L = subsets(w[old:split])
        out = []
        for mask in front:
            z = dotbits(mask, w)
            for i, v in enumerate(L):
                for j in table.get(key(z+v, p, -1), ()):
                    out.append(mask | ((i | (j << left)) << old))
        return out

    rk = key(arrsub(w[split:]), p, 1).astype(np.int32)
    order = np.argsort(rk)
    rk = rk[order]
    if len(front) > 32 and old <= 63:
        masks = np.asarray(front, dtype=np.int64)
        base = np.zeros(len(front), dtype=np.int64)
        for j in range(0, old, 8):
            lut = arrsub(w[j:min(j+8, old)])
            base += lut[(masks >> j) & (len(lut)-1)]
    else:
        base = np.fromiter((dotbits(m, w) for m in front), np.int64, len(front))

    small = min(left, 15)
    A = arrsub(w[old:old+small])
    B = arrsub(w[old+small:split])
    out = []
    total = len(front) << left
    for start in range(0, total, 65536):
        clock()
        t = np.arange(start, min(start+65536, total), dtype=np.int64)
        lm = t & ((1 << left)-1)
        raw = base[t >> left] + A[lm & (len(A)-1)] + B[lm >> small]
        target = key(raw, p, -1).astype(np.int32)
        lo = rk.searchsorted(target)
        hit = (lo < len(rk)) & (rk[np.minimum(lo, len(rk)-1)] == target)
        if not hit.any():
            continue
        hi = rk.searchsorted(target[hit], side="right")
        for idx, a, b in zip(t[hit].tolist(), lo[hit].tolist(), hi.tolist()):
            pre = front[idx >> left] | ((idx & ((1 << left)-1)) << old)
            for j in order[a:b]:
                out.append(pre | (int(j) << split))
        if len(out) > 1000000:
            raise FrontierLimit((p, len(out)))
    return out

def certificate(n, origin, mask, b):
    s, N = n//2, n-3
    half = [k for k in range(s)
            if b ^ (int(k >= origin) and ((mask >> (k-origin)) & 1))]
    support = sorted(half + [n-k for k in half])
    S = set(support)
    diffs = [0]*4
    w = (-1)**N
    for j in range(N+1):
        for h in range(4):
            if h+j in S:
                diffs[h] += w
        if j < N:
            w = -w*(N-j)//(j+1)
    assert support and diffs == [0]*4
    return n, support, diffs

def finish(n, origin, pos, front):
    s = n//2
    if front == [0]:
        origin = pos
    center = (-1)**s * comb(n, s)
    w, a = center, []
    for k in range(s, origin, -1):
        w = -w*k//(n-k+1)
        a.append(2*w)
    a.reverse()
    scale = gcd(center, *a)
    a = [v//scale for v in a]
    center //= scale
    c = [v*(n-2*k)**2 for k, v in enumerate(a, origin)]
    old = pos-origin
    # Suffix divisibility prunes only extensions impossible over the integers.
    ga = [0]*(len(a)+1)
    gc = ga.copy()
    for i in range(len(a)-1, old-1, -1):
        ga[i], gc[i] = gcd(ga[i+1], a[i]), gcd(gc[i+1], c[i])
    nodes = zeros = 0
    found = []

    def visit(i, x, y, mask, b):
        nonlocal nodes, zeros
        nodes += 1
        if nodes % 65536 == 0:
            clock()
        if i == len(a):
            if x == y == 0:
                if mask or b:
                    found.append(certificate(n, origin, mask, b))
                else:
                    zeros += 1
            return
        if x % ga[i] or y % gc[i]:
            return
        visit(i+1, x, y, mask, b)
        visit(i+1, x-a[i], y-c[i], mask | (1 << i), b)

    for mask in front:
        x, y = dotbits(mask, a), dotbits(mask, c)
        # b is the actual F(0), NOT fixed. Stored bits are F(k) XOR b.
        # F(s)=0 in both branches. The constant full profile has zero moments.
        for b in (0, 1):
            visit(old, -x-b*center, -y, mask, b)
    assert zeros == 1
    return s-pos, len(front), nodes, zeros, found

def solve(n):
    s = n//2
    pos = origin = 1
    front = [0]
    peak, where = 1, None
    for p in reversed(P[bisect_right(P, s):bisect_right(P, n)]):
        clock()
        d = n-p
        if front == [0]:
            origin = pos
        w = row(p, d, d+1-origin)
        front = extend(front, w, pos-origin, p)
        assert front
        pos = d+1
        if len(front) > peak:
            peak, where = len(front), p
    return (peak, where, *finish(n, origin, pos, front))

def run(start=LOW):
    excluded, stalled = 0, []
    last = None
    biggest = (0,)
    audit = sha256()
    for n in eligible:
        if n < start:
            continue
        try:
            peak, p, free, prefixes, nodes, zeros, found = solve(n)
        except Budget:
            print("time checkpoint; first unfinished n:", n)
            break
        except FrontierLimit as exc:
            stalled.append((n, exc.args[0]))
            continue
        if found:
            print("COUNTEREXAMPLE (n, reflected support, forward differences):", found[0])
            return
        excluded += 1
        last = n
        rec = (n, peak, p, free, prefixes, nodes, zeros)
        audit.update((repr(rec)+"\n").encode())
        if peak > biggest[0]:
            biggest = (peak, n, p)
        if excluded <= 3 or excluded % 100 == 0:
            print("exhausted (n, peak prefix pairs, prime, free center bits, final prefix pairs,"
                  " exact-search nodes, normalized zero profiles):", rec, flush=True)
    else:
        print("reached upper endpoint:", HIGH)
    print("search start:", start, "last exhausted:", last, "exhausted dimensions:", excluded,
          "peak (prefix pairs,n,p):", biggest, "unexhausted frontier limits:", stalled,
          "audit SHA256:", audit.hexdigest(), flush=True)

run()
```
