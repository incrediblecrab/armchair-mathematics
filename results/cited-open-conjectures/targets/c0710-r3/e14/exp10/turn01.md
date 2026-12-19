```python
import math
from bisect import bisect_left, bisect_right
from collections import Counter
import numpy as np

B = 100000
gcd, isqrt = math.gcd, math.isqrt

def square_hits(A, Q, lo, hi):
    hits = []
    for n in range(lo, hi + 1):
        x = A + n * Q
        if x >= 0 and isqrt(x)**2 == x:
            hits.append(n)
    return hits

def rotation_root(U, V, H, i, D, S):
    # The quadratic is a(t²-1)-2DUVt=0. Its half-discriminant is H²S².
    a = D * V**2 - i * H**2
    if a == 0:
        return None
    num, den = abs(D * U * V) + H * S, abs(a)
    g = gcd(num, den)
    M, L = num // g, den // g
    U, V = abs(U), abs(V) if a > 0 else -abs(V)
    assert M > L and D*(U*L - V*M)**2 == H**2*((D-i)*L**2 + i*M**2)
    return M, L

bench = square_hits(1, 24, 0, 99)
print("benchmark", len(bench), bench)
S = isqrt((4*12)**2 + (11*5)**2)
M, L = rotation_root(12, -5, 13, 4, 15, S)
A, Q = (15*L)**2, 15*(M*M-L*L)
assert (M, L, A, Q) == (43, 7, 225*49, 225*120)
print("control", (M, L), (A, Q), "anchor roots",
      [isqrt((A+n*Q)//225) for n in (0, 4, 11, 15)], flush=True)

# Ordered (s,r) incorporates both leg orders. The smaller of s,r is
# reduced i; s+r is reduced D. Restore every common multiplier afterward.
geom = [(s, r) for s in range(1, 99) for r in range(1, 100-s)
        if s != r and gcd(s, r) == 1]
ss, rr = np.array(geom, dtype=np.int64).T
ALL = (1 << len(geom)) - 1
primes = [101,103,107,109,113,127,131,137,139,149,151,157,
          163,167,173,179,181,191,193,197,199,211,223,227]
tables = []
for p in primes:
    inv = np.array([0] + [pow(x, -1, p) for x in range(1, p)], dtype=np.int64)
    qr = np.zeros(p, dtype=np.uint8)
    qr[np.arange(p)**2 % p] = 1
    c = (ss * inv[rr] % p)**2 % p
    # Test (sU)²+(rV)² after division by the unit square (rV)².
    # If V=0 mod p, use the all-pass mask: the original sum is a square.
    masks = np.array([
        int.from_bytes(np.packbits(qr[(1 + (z*z % p)*c) % p],
                                   bitorder="little").tobytes(), "little")
        for z in range(p)], dtype=object)
    assert masks[0] == ALL
    tables.append((p, inv, masks))

omega = np.zeros(2*B+1, dtype=np.uint8)
phi = np.arange(B+1, dtype=np.int64)
phi[2::2] //= 2
for p in range(3, 2*B+1, 2):
    if omega[p] == 0:
        omega[p::p] += 1
        if p <= B:
            phi[p::p] -= phi[p::p] // p
print("primitive parameter pairs", int(phi[2::2].sum() + phi[3::2].sum()//2),
      "ordered reduced geometries per retained pair", len(geom), flush=True)

support = np.zeros(24, dtype=np.int64)
stats, windows = Counter(), Counter()
best, witness = -1, None

def solve_batch(hh, ll):
    global best, witness
    uu, vv = hh*hh - ll*ll, 2*hh*ll
    acc = np.full(len(hh), ALL, dtype=object)
    for j, (p, inv, masks) in enumerate(tables):
        acc &= masks[((uu % p) * inv[vv % p]) % p]
        if j in (11, 15, 19, len(tables)-1):
            keep = np.flatnonzero(acc)
            if not len(keep):
                return
            hh, ll, uu, vv, acc = (x[keep] for x in (hh, ll, uu, vv, acc))
    for h, l, U, V, mask in zip(hh.tolist(), ll.tolist(), uu.tolist(),
                                 vv.tolist(), acc.tolist()):
        H = h*h + l*l
        while mask:
            bit = mask & -mask
            mask ^= bit
            s, r = geom[bit.bit_length()-1]
            stats["exact_isqrt_tests"] += 1
            X = (s*U)**2 + (r*V)**2
            S = isqrt(X)
            if S*S != X:
                continue
            stats["square_discriminants"] += 1
            i, d = min(s, r), s+r
            u, v = (U, V) if s < r else (V, U)
            root = rotation_root(u, v, H, i, d, S)
            if root is None:
                continue
            stats["reduced_roots_gt_one"] += 1
            M, L = root
            for g in range(1, 99//d + 1):
                D = g*d
                A, Q = (D*L)**2, D*(M*M-L*L)
                hits = square_hits(A, Q, D-99, 99)
                assert {0, g*i, D-g*i, D}.issubset(hits)
                stats["scaled_geometries"] += 1
                for b in range(100-D):
                    lo, hi = bisect_left(hits, -b), bisect_right(hits, 99-b)
                    count = hi-lo
                    windows[count] += 1
                    if count > best:
                        best = count
                        witness = dict(h=h, l=l, U=u, V=v if D*v*v > g*i*H*H else -v,
                                       H=H, i=g*i, D=D, M=M, L=L, b=b,
                                       a=A-b*Q, q=Q,
                                       indexed_roots=[(n+b, isqrt(A+n*Q))
                                                      for n in hits[lo:hi]])

for start in range(2, B+1, 1000):
    hs, ls = [], []
    for h in range(start, min(start+1000, B+1)):
        lo = 1 + (h & 1)
        # For coprime opposite-parity h,l the odd supports of
        # h,l,h-l,h+l are disjoint, and their union is the support of UV.
        score = omega[lo:h:2] + omega[h-lo:0:-2] + omega[h+lo:2*h:2]
        ix = np.flatnonzero(score >= 13-int(omega[h]))
        if not len(ix):
            continue
        l = lo + 2*ix
        ok = np.gcd(h, l) == 1
        l = l[ok]
        if len(l):
            support += np.bincount(score[ix[ok]] + omega[h], minlength=len(support))
            hs.append(np.full(len(l), h, dtype=np.int64))
            ls.append(l)
    if hs:
        hh, ll = np.concatenate(hs), np.concatenate(ls)
        for k in range(0, len(hh), 16384):
            solve_batch(hh[k:k+16384], ll[k:k+16384])
    end = min(start+999, B)
    if (start-2) % 25000 == 24000 or end == B:
        print("through h", end, "retained", int(support.sum()),
              "exact tests", stats["exact_isqrt_tests"], "best", best, flush=True)

print("retained by odd support", {i:int(x) for i,x in enumerate(support) if x})
print("counts", dict(stats))
print("all window counts, with multiplicity", sorted(windows.items()))
print("best witness", witness, flush=True)
```
