```python
from math import comb
from itertools import product
from collections import Counter
import base64, hashlib, zlib
import numpy as np
from sympy import primerange

def columns(r, p):
    return [tuple(((-1)**k * comb(r, k) * k**j) % p for j in range(4))
            for k in range(r + 1)]

def sums(cols, radix):
    a = np.empty((4, radix**len(cols)), dtype=np.int32)
    a[:, 0] = 0
    size = 1
    for c in cols:
        v = np.asarray(c, dtype=np.int32).reshape(4, 1)
        for d in range(1, radix):
            a[:, d*size:(d+1)*size] = a[:, :size] + d*v
        size *= radix
    return a

def keys(a, p, shift):
    assert p**4 < 2**63
    key = np.zeros(a.shape[1], dtype=np.int64)
    for j in range(4):
        key *= p
        key += (a[j] + int(shift[j])) % p
    return key

def matches(cols, radix, p, target):
    # Return every digit word, including all left indices sharing a key.
    h = len(cols)//2
    left = keys(sums(cols[:h], radix), p, (0,)*4)
    order = np.argsort(left)
    left = left[order]
    neg = [tuple(-x for x in c) for c in cols[h:]]
    t = min(len(neg), 10 if radix == 3 else 16)
    inner, outer = sums(neg[:t], radix), sums(neg[t:], radix)
    scale = radix**h
    for b in range(outer.shape[1]):
        wanted = keys(inner, p, [int(target[j]) + int(outer[j,b]) for j in range(4)])
        lower = np.searchsorted(left, wanted)
        ok = np.flatnonzero(left[np.minimum(lower, len(left)-1)] == wanted)
        upper = np.searchsorted(left, wanted[ok], side="right")
        for a, end in zip(ok, upper):
            offset = scale * (int(a) + b*inner.shape[1])
            for i in order[lower[a]:end]:
                yield offset + int(i)

def ternary(n, p):
    c = columns(n-p, p)
    target = tuple(sum(col[j] for col in c) % p for j in range(4))
    for word in matches(c, 3, p, target):
        ds = []
        for _ in c:
            word, digit = divmod(word, 3)
            ds.append(digit-1)
        yield tuple(ds)

def second(n, p, q, ds):
    # Bit 2*d encodes F(d); bit 2*d+1 encodes F(n-d).
    r, s = n-p, n-q
    c = columns(s, q)
    bybit = [None]*(2*s+2)
    for k, col in enumerate(c):
        bybit[2*k] = col
        bybit[2*(s-k)+1] = tuple(-x for x in col)
    covered, fixed, groups = 0, 0, []
    for k, d in enumerate(ds):
        a, b = 1 << (2*k), 1 << (2*(r-k)+1)
        covered |= a | b
        if d:
            fixed |= a if d == 1 else b
        else:
            groups.append(a | b)
    if fixed & 1:
        return
    groups.extend(1 << i for i in range(len(bybit)) if not (covered >> i) & 1)
    groups = [g for g in groups if not (g & 1)]  # F(0)=0 by complementation

    def colsum(m):
        v = [0]*4
        while m:
            bit = m & -m
            c = bybit[bit.bit_length()-1]
            for j in range(4):
                v[j] += c[j]
            m ^= bit
        return tuple(x % q for x in v)

    for word in matches([colsum(g) for g in groups], 2, q,
                        tuple(-x for x in colsum(fixed))):
        out = fixed
        while word:
            bit = word & -word
            out |= groups[bit.bit_length()-1]
            word ^= bit
        yield out

def joined(n, p, q):
    assert n//2 < q < p <= n
    ds = list(ternary(n, p))
    assert len(ds) == len(set(ds))
    out = [m for d in ds for m in second(n, p, q, d)]
    assert len(out) == len(set(out))
    return ds, sorted(out)

def direct(n, p, q):
    # Independent reference: actual binomial row, not Lucas columns or ties.
    w = n-q+1
    positions = [k for d in range(w) for k in (d,n-d)]
    cols = [[(-1)**k * comb(n,k) * k**j for j in range(4)] for k in positions[1:]]
    ok = np.ones(1 << len(cols), dtype=bool)
    for j in range(4):
        a = np.zeros(len(ok), dtype=np.int64)
        h = 1
        for c in cols:
            a[h:2*h] = a[:h] + c[j]
            h *= 2
        ok &= a % (p*q) == 0
    return [2*int(i) for i in np.flatnonzero(ok)]

for n,p,q in [(10,7,  0), (13,11,7), (15,13,11), (17,13,11),
              (19,13,11), (20,17,13)]:
    if not q:
        continue
    ds, masks = joined(n,p,q)
    c = columns(n-p,p)
    brute_d = {d for d in product((-1,0,1), repeat=len(c))
               if all(sum(x*v[j] for x,v in zip(d,c)) % p == 0 for j in range(4))}
    assert set(ds) == brute_d and masks == direct(n,p,q)
    print("direct check", (n,p,q), "D and normalized masks", len(ds),len(masks), flush=True)

def experiment(n,p,q,save=False):
    ds, masks = joined(n,p,q)
    w = n-q+1
    # Verify each surviving assignment independently with full-row coefficients.
    mod = p*q
    col = []
    for d in range(w):
        a = comb(n,d)
        for k in (d,n-d):
            col.append(tuple(((-1)**k*a*pow(k,j,mod)) % mod for j in range(4)))
    for m in masks:
        assert not m & 1
        used = [i for i in range(2*w) if m >> i & 1]
        assert all(sum(col[i][j] for i in used) % mod == 0 for j in range(4))
    size = (2*w+7)//8
    raw = b"".join(m.to_bytes(size,"little") for m in masks)
    print("join", (n,p,q), "width",w,"D by number of nonzeros",
          sorted(Counter(sum(x!=0 for x in d) for d in ds).items()),
          "normalized endpoint masks",len(masks),"sha256",hashlib.sha256(raw).hexdigest(),
          flush=True)
    if save:
        enc = base64.b85encode(zlib.compress(raw,9)).decode()
        if len(enc) <= 14000:
            print("sorted little-endian masks, bytes/mask",size,"zlib+b85",enc,flush=True)
    return masks

experiment(1353,1327,1321,True)
primes = list(primerange(8100,8300))
rows = []
for n in range(8193,8257):
    p,q = [x for x in primes if x <= n][-2:][::-1]
    if n+1 in primes or n-p < 3:
        continue  # already covered by the paper's elementary prime bound
    free_bound = n-p+1 + 2*(p-q)-1
    if n-p <= 16 and free_bound <= 30:
        rows.append((n,p,q))
for n,p,q in rows[:8]:
    experiment(n,p,q)
```
