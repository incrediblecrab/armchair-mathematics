```python
from collections import Counter
from itertools import combinations
from math import gcd

def normalized_lines(q):
    v = q*q + q + 1
    # Translate the unique ordered pair at difference 1 to (1,0).
    def extend(L, used):
        if len(L) == q+1:
            assert used == (1 << v)-2
            yield L
            return
        for x in range(L[-1]+1, v-(q-len(L))):
            new = 0
            for y in L:
                new |= (1 << (x-y)) | (1 << (v+y-x))
            if new.bit_count() == 2*len(L) and not (new & used):
                yield from extend(L+(x,), used | new)
    yield from extend((0,1), 2 | (1 << (v-1)))

def rank(cols):
    piv = {}
    for a in cols:
        while a:
            j = a.bit_length()
            if j not in piv:
                piv[j] = a
                break
            a ^= piv[j]
    return len(piv)

def all_translates(n, B, fs):
    d = len(B)
    top = 1 << d
    for f in fs:
        assert f.bit_length() == d+1 and f & 1
        p = [1]
        for _ in range(1,n):
            x = p[-1] << 1
            p.append(x ^ f if x & top else x)
        for u in range(1,n):
            if gcd(u,n) != 1:
                continue
            c = [p[(u*i) % n] for i in range(n)]
            if all(rank(c[(b+t) % n] for b in B) == d for t in range(n)):
                return f,u
    raise AssertionError((n,B))

def coeff(q,m):
    return 2*q*(m+1) + q*(q-1)*(m+1)**2

portfolio = {
    (2,1):(0x7,), (2,2):(0x23,),
    (3,1):(0xb,), (3,2):(0x87,0x89),
    (4,1):(0x13,0x17), (5,1):(0x23,), (7,1):(0x95,0xd7),
}
total = 0
ranks_checked = 0
for q in range(2,8):
    v = q*q+q+1
    lines = list(normalized_lines(q))
    for m in (1,2,3):
        if coeff(q,m) <= 1 << (q*m):
            continue
        n = v*m
        usage = Counter()
        for L in lines:
            for a in L:
                residues = {(x-a) % v for x in L}
                B = tuple(i for i in range(1,n) if i % v in residues)
                f,u = all_translates(n,B,portfolio[q,m])
                usage[hex(f)] += 1
        tested = (q+1)*len(lines)
        assert sum(usage.values()) == tested
        total += tested
        ranks_checked += n*tested
        print((q,m), "lines", len(lines), "pointed instances", tested,
              "modulus counts", dict(usage), flush=True)

q,m = 3,3
B = tuple(i for i in range(1,39) if i % 13 in (0,1,3,9))
print("seed independent rank certificate", all_translates(39,B,(0xa49,)))
print("all exceptional pointed instances", total, "certified translate ranks", ranks_checked)
print("screen boundaries (q,m,numerator,denominator)",
      [(q,m,coeff(q,m),1 << (q*m)) for q,m in ((2,3),(3,3),(4,2),(7,1),(8,1))])
```
