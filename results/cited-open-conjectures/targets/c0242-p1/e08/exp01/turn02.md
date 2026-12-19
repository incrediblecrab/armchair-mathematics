```python
from bisect import bisect_right
from collections import defaultdict
from hashlib import sha256
from math import comb, gcd, isqrt
from time import monotonic
import numpy as np

START, HIGH = 15724, 16384
prime = bytearray(b"\1") * (HIGH + 2)
prime[:2] = bytes(2)
for i in range(2, isqrt(HIGH + 1) + 1):
    if prime[i]:
        prime[i*i::i] = bytes(len(prime[i*i::i]))
P = [i for i in range(HIGH + 2) if prime[i]]
todo = [n for n in range(START, HIGH+1, 2) if not any(prime[n-2:n+2])]
print("Remaining eligible dimensions:", len(todo), "first/last:", todo[0], todo[-1], flush=True)

class Budget(Exception): pass
class Limit(Exception): pass

deadline = monotonic() + 260
def clock():
    if monotonic() > deadline:
        raise Budget

invtab = {}
def row(p, d, length):
    inv = invtab.setdefault(p, [0, 1])
    for j in range(len(inv), length):
        inv.append(-(p//j)*inv[p % j] % p)
    w = 1
    a = []
    for j in range(length):
        a.append(w | ((w*(d-2*j)**2 % p) << 32))
        if j+1 < length:
            w = w*(j-d)*inv[j+1] % p
    return a[::-1]

def dot(m, w):
    z = 0
    while m:
        u = m & -m
        z += w[u.bit_length()-1]
        m -= u
    return z

def subs(w):
    a = [0]
    for v in w:
        a += [x+v for x in a]
    return a

def arr(w):
    a = np.empty(1 << len(w), np.int64)
    a[0] = 0
    for j, v in enumerate(w):
        h = 1 << j
        np.add(a[:h], v, out=a[h:2*h])
    return a

def key(z, p, sign):
    return (((sign*(z >> 32)) % p) << 14) | ((sign*(z & 0xffffffff)) % p)

def extend(front, w, old, p):
    g = len(w)-old
    r = min(21, g, (g+(len(front)-1).bit_length()+1)//2)
    l = g-r
    cut = old+l
    out = []
    if g <= 14 and len(front) <= 16:
        table = defaultdict(list)
        for j, z in enumerate(subs(w[cut:])):
            table[key(z, p, 1)].append(j)
        L = subs(w[old:cut])
        for m in front:
            base = dot(m, w)
            for i, z in enumerate(L):
                for j in table.get(key(base+z, p, -1), ()):
                    out.append(m | (i << old) | (j << cut))
        return out

    rk = key(arr(w[cut:]), p, 1).astype(np.int32)
    order = np.argsort(rk).astype(np.int32)
    rk = rk[order]
    bloom = None
    if r >= 15:
        bm = (1 << min(24, r+4))-1
        bloom = np.zeros(bm+1, dtype=np.bool_)
        bloom[rk & bm] = True

    fm = np.asarray(front, dtype=np.int64) if old <= 63 else None
    if len(front) <= 32:
        base = np.array([dot(m, w) for m in front], dtype=np.int64)
    else:
        base = np.zeros(len(front), dtype=np.int64)
        if fm is None:
            width = (old+7)//8
            bs = np.frombuffer(b"".join(m.to_bytes(width, "little") for m in front),
                               dtype=np.uint8).reshape(-1, width)
        for j in range(0, old, 8):
            lut = arr(w[j:min(j+8, old)])
            idx = (fm >> j) & (len(lut)-1) if fm is not None else bs[:, j//8]
            base += lut[idx]

    small = min(l, 15)
    A, B = arr(w[old:old+small]), arr(w[old+small:cut])
    total = len(front) << l
    for start in range(0, total, 65536):
        clock()
        t = np.arange(start, min(start+65536, total), dtype=np.int64)
        lm = t & ((1 << l)-1)
        z = base[t >> l] + A[lm & (len(A)-1)] + B[lm >> small]
        target = key(z, p, -1).astype(np.int32)
        if bloom is not None:
            use = bloom[target & bm]
            t, target = t[use], target[use]
        lo = rk.searchsorted(target)
        hit = (lo < len(rk)) & (rk[np.minimum(lo, len(rk)-1)] == target)
        if not hit.any():
            continue
        t, lo = t[hit], lo[hit]
        count = rk.searchsorted(target[hit], side="right")-lo
        nh = int(count.sum())
        if len(out)+nh > 2000000:
            raise Limit((p, len(out)+nh))
        tj = np.repeat(t, count)
        ix = np.arange(nh) + np.repeat(lo-(np.cumsum(count)-count), count)
        rhs = order[ix].astype(np.int64)
        if len(w) <= 63:
            out.extend((fm[tj >> l] | ((tj & ((1 << l)-1)) << old) | (rhs << cut)).tolist())
        else:
            out.extend(front[i >> l] | ((i & ((1 << l)-1)) << old) | (j << cut)
                       for i,j in zip(tj.tolist(), rhs.tolist()))
    return out

def certificate(n, origin, mask, b):
    s, N = n//2, n-3
    half = [k for k in range(s) if b ^ (0 if k < origin else ((mask >> (k-origin)) & 1))]
    H = set(half + [n-k for k in half])
    w, D = (-1)**N, [0]*4
    for j in range(N+1):
        for h in range(4):
            if h+j in H:
                D[h] += w
        if j < N:
            w = -w*(N-j)//(j+1)
    assert H and D == [0]*4
    return n, sorted(H), D

def finish(n, origin, pos, front):
    if front == [0]:
        origin = pos
    s = n//2
    C = (-1)**s * comb(n, s)
    w, a = C, []
    for k in range(s, origin, -1):
        w = -w*k//(n-k+1)
        a.append(2*w)
    a.reverse()
    scale = gcd(C, *a)
    a, C = [v//scale for v in a], C//scale
    c = [v*(n-2*k)**2 for k,v in enumerate(a, origin)]
    old = pos-origin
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
        elif x % ga[i] == 0 and y % gc[i] == 0:
            visit(i+1, x, y, mask, b)
            visit(i+1, x-a[i], y-c[i], mask | (1 << i), b)
    for m in front:
        x, y = dot(m, a), dot(m, c)
        for b in (0, 1):
            visit(old, -x-b*C, -y, m, b)
    assert zeros == 1
    return s-pos, len(front), nodes, zeros, found

def solve(n):
    pos = origin = 1
    front = [0]
    peak, where = 1, None
    for p in reversed(P[bisect_right(P, n//2):bisect_right(P, n)]):
        clock()
        if front == [0]:
            origin = pos
        d = n-p
        front = extend(front, row(p, d, d+1-origin), pos-origin, p)
        assert front
        pos = d+1
        if len(front) > peak:
            peak, where = len(front), p
    return (peak, where, *finish(n, origin, pos, front))

audit = sha256()
done, stalled = [], []
biggest = (0, 0, 0)
for n in todo:
    try:
        peak, p, free, prefixes, nodes, zeros, found = solve(n)
    except Budget:
        print("Time checkpoint; first unfinished in current sweep:", n)
        break
    except Limit as e:
        stalled.append((n, e.args[0]))
        print("Frontier limit, NOT exhausted:", stalled[-1], flush=True)
        continue
    if found:
        print("COUNTEREXAMPLE (n, reflected support, four exact forward differences):", found[0])
        break
    rec = (n, peak, p, free, prefixes, nodes, zeros)
    audit.update((repr(rec)+"\n").encode())
    done.append(n)
    if peak > biggest[0]:
        biggest = (peak, n, p)
    if len(done) <= 3 or len(done) % 25 == 0:
        print("Exhausted (n, peak, p, free, final prefixes, exact nodes, normalized zeros):",
              rec, flush=True)
else:
    print("Reached upper endpoint.")
print("Count:", len(done), "last exhausted:", done[-1:] or None, "largest (peak,n,p):", biggest,
      "stalled:", stalled, "audit SHA256:", audit.hexdigest(), flush=True)
```
