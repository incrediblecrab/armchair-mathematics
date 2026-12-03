```python
from itertools import combinations, product
from math import gcd, comb
from collections import Counter
import base64, json, zlib
import numpy as np

units = [u for u in range(35) if gcd(u, 35) == 1]
seen, reps = set(), []
for tail in combinations(range(1, 35), 4):
    B = (0,) + tail
    if B not in seen:
        reps.append(B)
        seen.update(tuple(sorted(u*(x-y) % 35 for x in B))
                    for u in units for y in B)
assert len(seen) == comb(34, 4)
print("five-set affine classes:", len(reps), flush=True)

def mul(x, y, d):
    modulus = {3: 0b1011, 4: 0b10011}[d]
    v = 0
    while y:
        if y & 1:
            v ^= x
        x <<= 1
        if x >> d:
            x ^= modulus
        y >>= 1
    return v

def powers(w, p, d):
    a = [1]
    for _ in range(p-1):
        a.append(mul(a[-1], w, d))
    assert len(set(a)) == p and mul(a[-1], w, d) == 1
    return a

def columns(p, w, z, H):
    d, q = (4 if p == 5 else 3), 35//p
    a = powers(w, p, d)
    return [mul(a[i % p], z[i % q], d) |
            sum(((r >> (i % q)) & 1) << (d+j) for j, r in enumerate(H))
            for i in range(35)]

def planes(n):
    return [(a, b, a ^ b) for a in range(1, 1 << n)
            for b in range(a+1, 1 << n) if b < (a ^ b)]

# Index the kernel of every ordered five-column field matrix.
# Index zero means field rank below d; all other indices encode the
# complete list of nonzero dependencies, not just a chosen basis.
def kernel_table(d):
    K = [(x,) for x in range(1, 32)] if d == 4 else planes(5)
    def signature(k):
        return sum(1 << (x-1) for x in k)
    K.sort(key=signature)
    signatures = np.array([signature(k) for k in K]+[1 << 31], np.uint32)
    keys = np.arange(1 << (5*d), dtype=np.uint32)
    cols = [((keys >> (i*d)) & ((1 << d)-1)).astype(np.uint8)
            for i in range(5)]
    total = np.zeros(len(keys), np.uint8)
    sig = np.zeros(len(keys), np.uint32)
    prev = 0
    for step in range(1, 32):
        g = step ^ (step >> 1)
        total ^= cols[(g ^ prev).bit_length()-1]
        sig |= (total == 0).astype(np.uint32) << (g-1)
        prev = g
    ix = np.searchsorted(signatures, sig)
    lut = np.where(signatures[ix] == sig, ix+1, 0).astype(np.uint8)
    return lut, [()] + K

def parities(B, q):
    out = [0]
    for x in B:
        out += [m ^ (1 << (x % q)) for m in out]
    return out

def nonzero_images(q, rows):
    return [sum(1 << j for j, H in enumerate(rows)
                if any((r & v).bit_count() & 1 for r in H))
            for v in range(1 << q)]

strings = "1112229 1122334 1212459 12345fc 1341346 1112244 12478be 111234e 1112626 1124357".split()
Z16 = [tuple(int(c, 16) for c in s) for s in strings]
F16 = [columns(5, 8, z, ()) for z in Z16]
lut16, K16 = kernel_table(4)
lut16 = lut16.tobytes()
dep16 = [0]+[k[0] for k in K16[1:]]
rows16 = [(r,) for r in range(1, 128)]
nz16 = nonzero_images(7, rows16)
cert, first16 = {}, Counter()

for B in reps:
    tests = []
    for u in units:
        U = tuple(u*x % 35 for x in B)
        shifts = [tuple((x+t) % 35 for x in U) for t in range(7)]
        accept = []
        for S in shifts:
            parity = parities(S, 7)
            accept.append([nz16[parity[k]] for k in dep16])
        tests.append((u, list(zip(shifts, accept))))
    for j, f in enumerate(F16):
        for u, tests_u in tests:
            possible = (1 << 127)-1
            for (a,b,c,d,e), accept in tests_u:
                key = f[a] | (f[b]<<4) | (f[c]<<8) | (f[d]<<12) | (f[e]<<16)
                possible &= accept[lut16[key]]
                if not possible:
                    break
            if possible:
                idx = (possible & -possible).bit_length()-1
                cert[B] = (5, 8, Z16[j], rows16[idx], u)
                first16[j] += 1
                break
        if B in cert:
            break

remaining = [B for B in reps if B not in cert]
print("F16 hits by first string:", [first16[j] for j in range(10)],
      "remaining:", len(remaining), flush=True)

Z8 = [(0,)*j + (1,) + tail for j in range(5)
      for tail in product(range(8), repeat=4-j)]
rows8 = [(a,b) for a,b,c in planes(5)]
assert len(Z8) == 4681 and len(rows8) == 155
lut8, K8 = kernel_table(3)
deps8 = np.array([(0,0,0)] + K8[1:], np.uint8)
mask64 = (1 << 64)-1
nz8 = np.array([[(v >> s) & mask64 for s in (0,64,128)]
                for v in nonzero_images(5, rows8)], np.uint64)
za = np.array(Z8, np.uint8)
F8 = {}
for w in (2, 3):
    a = powers(w, 7, 3)
    mt = np.array([[mul(x,y,3) for y in range(8)] for x in range(8)],
                  np.uint16)
    F8[w] = np.stack([mt[a[i % 7], za[:, i % 5]] for i in range(35)])

profiles = Counter()
for B in remaining:
    works = []
    for w, f in F8.items():
        possible = None
        for t in range(5):
            S = tuple((x+t) % 35 for x in B)
            parity = np.array(parities(S, 5), np.uint8)
            images = parity[deps8]
            accept = nz8[images[:,0]] & nz8[images[:,1]] & nz8[images[:,2]]
            key = f[S[0]].copy()
            for j in range(1,5):
                key |= f[S[j]] << (3*j)
            current = accept[lut8[key]]
            if possible is None:
                possible = current
            else:
                possible &= current
            if not np.any(possible):
                break
        hits = np.flatnonzero(np.any(possible, axis=1))
        if hits.size:
            works.append(w)
            if B not in cert:
                i = int(hits[0])
                v = sum(int(word) << (64*j) for j,word in enumerate(possible[i]))
                h = (v & -v).bit_length()-1
                cert[B] = (7, w, Z8[i], rows8[h], 1)
    profiles[tuple(works)] += 1

# Independent verification on the original B, including all 35 shifts.
checked = 0
for B, (p,w,z,H,u) in cert.items():
    f = columns(p,w,z,H)
    for t in range(35):
        sums = {0}
        for b in B:
            v = f[u*(b+t) % 35]
            sums |= {s ^ v for s in sums}
        assert sums == set(range(32)), (B,t,p,w,z,H,u)
        checked += 1

miss = [B for B in reps if B not in cert]
print("F8 success profiles (omega choices among 2,3):", dict(profiles))
print("certified classes:", len(cert), "verified translates:", checked)
print("misses:", miss)
print("examples:", [next(((B,c) for B,c in cert.items() if c[0] == p), None)
                    for p in (5,7)])
# Archive entry order is the lexicographic affine-representative order above.
# Entries are null for misses, otherwise [p,omega,z,H,dilation].
raw = json.dumps([cert.get(B) for B in reps], separators=(',',':')).encode()
print("certificates (base64 of zlib-compressed JSON):",
      base64.b64encode(zlib.compress(raw, 9)).decode())
```
