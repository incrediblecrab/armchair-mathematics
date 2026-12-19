```python
from collections import Counter
import numpy as np
from sympy import primerange

N = 8223
m = 4112
grid = np.arange(m, dtype=np.int32)

def signed(n, length):
    a = [1]
    for i in range(1, length):
        a.append((-a[-1] * (n + 1 - i)) // i)
    return a

B = signed(N, m)
H = [0] + [-v for v in signed(N-2, m-1)]
assert all(v % 4111 == 4110 for v in H[1:])

def lucas_mask(n, offset, p):
    k = grid - offset
    ok = k >= 0
    k = np.maximum(0, k)
    while n:
        ok &= k % p <= n % p
        n //= p
        k //= p
    ok &= k == 0
    return int.from_bytes(np.packbits(ok, bitorder="little").tobytes(), "little")

def mask(I):
    return sum(1 << i for i in I)

def indices(x):
    while x:
        b = x & -x
        yield b.bit_length()-1
        x ^= b

def runs(I):
    out = []
    for i in sorted(I):
        if out and out[-1][1]+1 == i:
            out[-1] = (out[-1][0], i)
        else:
            out.append((i, i))
    return out

primes = [int(p) for p in primerange(2, N+1)]
supports = {p: lucas_mask(N, 0, p) | lucas_mask(N-2, 1, p) for p in primes}
free = mask(range(26, 4099))

def keys(I, p, sign, balance=False):
    b = np.zeros(1, dtype=np.int32)
    h = b.copy()
    if balance:
        s = b.copy()
    for i in I:
        x, y = sign*(B[i] % p), sign*(H[i] % p)
        b = np.concatenate((b-x, b, b+x))
        h = np.concatenate((h-y, h, h+y))
        if balance:
            s = np.concatenate((s-sign, s, s+sign))
    v = (b % p)*p + h % p
    return v if not balance else v.astype(np.int64)*64 + s + 31

def joined(I, p, balance=False):
    cut = len(I)//2
    l = keys(I[:cut], p, 1, balance)
    r = keys(I[cut:], p, -1, balance)
    return cut, l, r

checked = set()
while True:
    opts = [(a.bit_count(), -p, a) for p in primes
            if (a := supports[p] & free) and a.bit_count() <= 23 and (p,a) not in checked]
    if not opts:
        break
    _, negp, a = min(opts)
    p = -negp
    checked.add((p,a))
    I = list(indices(a))
    cut, l, r = joined(I,p)
    sr = np.sort(r)
    cnt = np.searchsorted(sr,l,"right") - np.searchsorted(sr,l,"left")
    count = int(cnt.sum(dtype=np.int64))
    assert count >= 1
    li = np.flatnonzero(cnt)
    ri = np.flatnonzero(np.isin(r,l))
    dead = [i for J,rows in ((I[:cut],li),(I[cut:],ri))
            for j,i in enumerate(J) if np.all((rows//3**j)%3 == 1)]
    if dead:
        free &= ~mask(dead)
        print("global join", p, "trits",len(I),"solutions",count,"forced zero",runs(dead))
    elif p in (2053,37):
        print("global join",p,"trits",len(I),"solutions",count,"no forced zeros")

print("globally free", free.bit_count(), runs(indices(free)))
possible = free

def firsts(I, p, balance=False):
    cut,l,r = joined(I,p,balance)
    # A first nonzero in the right half requires the entire left half zero.
    zero_key = 31 if balance else 0
    good_left = np.flatnonzero(np.isin(l,r))
    good_right = np.flatnonzero(r == zero_key)
    out = set()
    for J,rows in ((I[:cut],good_left),(I[cut:],good_right)):
        for i in J:
            digit = rows % 3
            if np.any(digit != 1):
                out.add(i)
            rows = rows[digit == 1]//3
    return out

# Here the selected indices are the whole remaining suffix, so the exact
# sum(a)=0 may be included without constraining any untested tail trit.
last = list(indices(free))[-20:]
good = firsts(last,10007,True)
possible &= ~mask(set(last)-good)
print("balanced full-suffix test:",len(last),"first indices retained",sorted(good))

for cap in (14,18,22):
    before = possible.bit_count()
    kills = Counter()
    for p in reversed(primes):
        a = supports[p] & free
        tail = []
        while a and len(tail) < cap:
            i = a.bit_length()-1
            tail.append(i)
            a ^= 1 << i
        targets = mask(tail) & possible
        if not targets:
            continue
        lo = (targets & -targets).bit_length()-1
        I = [i for i in reversed(tail) if i >= lo]
        good = firsts(I,p)
        eliminated = targets & ~mask(good)
        if eliminated:
            possible &= ~eliminated
            kills[p] = eliminated.bit_count()
    print("first-index cap",cap,"excluded",before-possible.bit_count(),
          "remaining",possible.bit_count(),"distinct rejecting primes",len(kills))
print("unexcluded first indices:",runs(indices(possible)))
print("All indices outside each tested row remained live; no full profile inferred.")
```
