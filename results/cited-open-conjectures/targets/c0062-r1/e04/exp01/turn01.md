```python
from collections import defaultdict, Counter
from functools import cache
from itertools import permutations

# Expand H in x and z, before any coefficient extraction.
H = {(0, 0, 0, 0): 1}
for i, l in permutations(range(3), 2):
    for e in (0, 1):
        D = defaultdict(int, H)
        for key, c in H.items():
            w = list(key)
            w[i] += 1
            w[l] -= 1
            w[3] += e
            D[tuple(w)] -= c
        H = {key: c for key, c in D.items() if c}
assert [H.get((0, 0, 0, j), 0) for j in range(7)] == [6,12,18,18,18,12,6]
orbits = defaultdict(Counter)
for (u, v, w, j), c in H.items():
    orbits[tuple(sorted((u, v, w)))][j] += c
print("shift orbits:", len(orbits), flush=True)

def qint(f, n, cap=None):
    end = len(f) + n - 1
    if cap is not None:
        end = min(end, cap + 1)
    g = []
    x = 0
    for i in range(end):
        if i < len(f):
            x += f[i]
        if i >= n:
            x -= f[i-n]
        g.append(x)
    return g

def test(s):
    # Radix larger than the total mass of either sign before G:
    # ||H||_1 <= 2^12, <= s+1 patterns, and the sum of the three
    # Gaussian upper indices is <= 4s. Thus decoding has no carries.
    width = (4*s + (s+1).bit_length() + 14 + 7)//8
    bits = 8*width

    def gb(n, r):
        if not 0 <= r <= n:
            return 0
        return gaussian(n, min(r, n-r))

    @cache
    def gaussian(n, r):
        if r == 0:
            return 1
        return gb(n-1, r-1) + (gb(n-1, r) << (bits*r))

    P = N = 0
    for delta, h in orbits.items():
        a1, a2, a3 = [s+d for d in delta]
        if min(a1, a2, a3) < 0 or max(a1, a2, a3) > 2*s:
            continue
        T = 0
        for p in range(s+1):
            v = p-(a3-s)
            if 0 <= v <= s:
                term = gb(s,p)*gb(s,v)*gb(2*s-p-v,a1-v)
                T += term << (bits*p*v)
        shift = sum(d*d for d in delta)//2
        for j, c in h.items():
            mass = (abs(c)*T) << (bits*(shift+j))
            if c > 0:
                P += mass
            else:
                N += mass
    gaussian.cache_clear()

    def unpack(x, length):
        buf = x.to_bytes(width*length, "little")
        return [int.from_bytes(buf[i:i+width], "little")
                for i in range(0, len(buf), width)]

    length = max(P.bit_length(), N.bit_length())//bits + 1
    pos, neg = unpack(P, length), unpack(N, length)
    raw = [p-n for p,n in zip(pos,neg)]
    assert all(c % 6 == 0 for c in raw)
    inner = [c//6 for c in raw]
    while inner and not inner[-1]:
        inner.pop()
    A = inner[:]
    for i in range(2, s+1):
        for n in (i,i+2,i+4):
            A = qint(A,n)
    E = (5*s*s+9*s)//2
    assert A and len(A) <= E+1 and A[0] == 1
    fac = [1]
    for n in range(1,3*s+1):
        fac = qint(fac,n,s+6)
    at = lambda f,j: f[j] if j < len(f) else 0
    assert all(at(A,j) == at(fac,j) for j in range(s+1))
    gaps = [at(fac,s+r)-at(A,s+r) for r in range(1,7)]
    bad = [(E-j,c) for j,c in enumerate(A) if c < 0]
    if bad:
        print("NEGATIVE (s,k,d,coefficient):", (s,2,*bad[0]), flush=True)
    lo = E+1-len(A)
    return (lo,E,len(A),sum(c==0 for c in A),len(bad),
            A[0],A[-1],at(A,s+1),gaps,inner)

tot = Counter()
for s in list(range(1,33)) + [36,40]:
    lo,E,L,holes,bad,lead,trail,edge,gaps,inner = test(s)
    tot.update(cases=1, inspected=E+1, positive=L-holes-bad,
               zero=lo+holes, negative=bad, interior_zeros=holes)
    if s <= 6 or s in (8,12,16,24,32,36,40) or bad:
        print("s",s,"support hull",(lo,E),"endpoint coeffs",(trail,lead),
              "holes",holes,"A[E-s-1]",edge,"factorial minus A at j=s+1..s+6",
              gaps,"inner negatives",sum(x<0 for x in inner),flush=True)
    if s <= 4:
        print("inner, increasing upper offset:",inner,flush=True)
print("TOTAL",dict(tot))
```
