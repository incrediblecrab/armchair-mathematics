```python
from itertools import product
from math import comb
from bisect import bisect_left
from collections import Counter
import numpy as np
from sympy import primerange

n = 8195
primes = list(reversed(list(primerange(n // 2 + 1, 8192))))
gaps = [(p - q, p, q) for p, q in zip(primes, primes[1:])]
print("prime count, endpoints:", len(primes), primes[0], primes[-1])
print("gaps >= 24 (width, previous prime, prime):",
      [g for g in gaps if g[0] >= 24], flush=True)

# left[h]=F(h), right[h]=F(8191+h). Enumerate the endpoint constraints
# before normalizing, so the seed does not silently assume reflection.
ends = []
for left in product(range(2), repeat=5):
    for right in product(range(2), repeat=5):
        if all(right[h+1] == left[h] for h in range(4)) and \
           len({b-a for a, b in zip(left, right)}) == 1:
            ends.append((left, right))
print("endpoint solutions before complementation:", ends)
assert ends == [((0,)*5, (0,)*5), ((1,)*5, (1,)*5)]

# Store H=X+1 by its disjoint one/two bitmasks, and Y by its plus/minus
# bitmasks. Compatibility is exactly H.one == (Y.plus | Y.minus).
# Shifting X by one costs nothing: d>=4 and the odd tests have degree <=3.
H = [(0, 0)]
Y = [(0, 0)]
prev = 4
peak = (1, 8191)
nontrivial_stages = 0

def sparse_sum(bits, weights):
    v = 0
    while bits:
        bit = bits & -bits
        v += weights[bit.bit_length()-1]
        bits ^= bit
    return v

def residues(a, b, second, p):
    s = np.zeros(1, dtype=np.int32)
    t = np.zeros(1, dtype=np.int32)
    for u, v in zip(a, b):
        s = np.concatenate((s, (s+u) % p, (s+second*u) % p))
        t = np.concatenate((t, (t+v) % p, (t+second*v) % p))
    return s, t

def unpack(code, k):
    one = two = 0
    while code:
        code, trit = divmod(code, 3)
        if trit == 1:
            one |= 1 << k
        elif trit == 2:
            two |= 1 << k
        k += 1
    return one, two

def extend(table, a, b, second, p, lo):
    mid = lo + (len(a)-lo)//2
    s, t = residues(a[lo:mid], b[lo:mid], second, p)
    keys = s*p+t
    order = np.argsort(keys)
    keys = keys[order]
    u, v = residues(a[mid:], b[mid:], second, p)
    out = []
    for one, two in table:
        A = (sparse_sum(one, a) + second*sparse_sum(two, a)) % p
        B = (sparse_sum(one, b) + second*sparse_sum(two, b)) % p
        targets = ((-A-u) % p)*p + ((-B-v) % p)
        low = np.searchsorted(keys, targets)
        hits = np.flatnonzero((low < len(keys)) &
                              (keys[np.minimum(low, len(keys)-1)] == targets))
        high = np.searchsorted(keys, targets[hits], side="right")
        for j, stop in zip(hits, high):
            c, e = unpack(int(j), mid)
            for i in order[low[j]:stop]:
                f, g = unpack(int(i), lo)
                out.append((one|c|f, two|e|g))
    return out

for p in primes[1:]:
    d = n-p
    gap = d-prev
    if gap > 24 or max(len(H), len(Y))*3**((gap+1)//2) > 15_000_000:
        print("first deferred extension: prime, fixed-through index, new-through index,"
              " H prefixes, Y prefixes:", p, prev, d, len(H), len(Y))
        if len(H)+len(Y) <= 12:
            print("incoming H and Y bitmasks:", H, Y)
        break
    w = [1]
    for k in range(d):
        w.append((-w[-1]*(d-k)*pow(k+1, -1, p)) % p)
    z = [(n-2*k) % p for k in range(d+1)]
    a = [v*t % p for v,t in zip(w,z)]
    b = [v*t*t % p for v,t in zip(w,z)]
    c = [v*t % p for v,t in zip(b,z)]
    assert sum(a) % p == sum(c) % p == 0
    HH = extend(H, a, c, 2, p, prev+1)
    YY = extend(Y, w, b, -1, p, prev+1)
    common = {i for i,j in HH} & {i|j for i,j in YY}
    H = [(i,j) for i,j in HH if i in common]
    Y = [(i,j) for i,j in YY if (i|j) in common]
    assert (0,0) in H and (0,0) in Y
    if len(H)+len(Y) > 2:
        nontrivial_stages += 1
    if max(len(H),len(Y)) > peak[0]:
        peak = (max(len(H),len(Y)), p)
    if d < 65 or gap >= 20 or len(common) > 1:
        print("p,d,raw H/Y,compatible H/Y,masks:", p,d,len(HH),len(YY),
              len(H),len(Y),len(common), flush=True)
    prev = d
else:
    assert prev == 4096
    k = 4097
    z = [n-2*j for j in range(k+1)]
    w = [1]
    for j in range(k):
        w.append(-w[-1]*(n-j)//(j+1))
    Q = [[v*t**r for v,t in zip(w,z)] for r in range(4)]
    def finish(table, second, orders):
        out = []
        for i,j in table:
            for a,b in [(0,0),(1<<k,0),(0,1<<k)]:
                u,v = i|a,j|b
                if all(sparse_sum(u,Q[r])+second*sparse_sum(v,Q[r]) == 0
                       for r in orders):
                    out.append((u,v))
        return out
    HH, YY = finish(H,2,(1,3)), finish(Y,-1,(0,2))
    print("integer half-moment survivors H/Y:",len(HH),len(YY))
    joined = 0
    for ones,twos in HH:
        for pos,neg in YY:
            if ones != (pos|neg):
                continue
            joined += 1
            L,R = twos|pos,twos|neg
            support = [j for j in range(k+1) if L>>j & 1]
            support += [n-j for j in reversed(range(k+1)) if R>>j & 1]
            if support:
                for m in range(n,-1,-1):
                    diff = sum((-1)**(m-j)*comb(m,j) for j in support if j<=m)
                    if diff:
                        print("support, exact degree, highest difference:",
                              support, m, diff)
                        break
    print("joined normalized profiles, including zero:",joined)

print("last fully processed prime, index, peak compatible table, nontrivial stages:",
      n-prev, prev, peak, nontrivial_stages)
```
