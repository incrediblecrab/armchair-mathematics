```python
from collections import Counter
from fractions import Fraction
from functools import cache
from math import gcd, lcm, prod
from shutil import which

@cache
def partitions(n, cap):
    if n == 0:
        return ((),)
    return tuple((j,) + p for j in range(min(n, cap), 0, -1)
                 for p in partitions(n-j, j))

@cache
def centralizer_factor(k, p):
    Q = 2**k
    exponent = sum(sum(j >= i for j in p)**2 for i in range(1, max(p)+1))
    factor = 1
    for m in Counter(p).values():
        for i in range(1, m+1):
            exponent -= i
            factor *= Q**i - (-1)**(k*i)
    return Q**exponent * factor

def test(n):
    U = 2**(n*(n-1)//2) * prod(2**i-(-1)**i for i in range(1,n+1))
    S, G = U//3, U//9
    H = 2**((n//2)**2) * prod(2**(2*i)-1 for i in range(1,n//2+1))
    L = lcm(*(2**i-(-1)**i for i in range(1,n+1)))
    owner, orbits = {}, []
    for k in range(1, n+1):
        m = 2**k - (-1)**k
        for a in range(0, L, L//m):
            if a in owner:
                continue
            orbit, b = [], a
            while b not in owner:
                owner[b] = len(orbits)
                orbit.append(b)
                b = -2*b % L
            assert b == a and len(orbit) == k
            orbits.append(tuple(orbit))
    lengths = [len(o) for o in orbits]
    dets = [sum(o)%L for o in orbits]
    T = L//3
    shift = [owner[(o[0]+T)%L] for o in orbits]
    reflect = [[owner[(2*t-o[0])%L] for o in orbits] for t in (0,T,2*T)]
    options = [
        [(k*m, p, centralizer_factor(k,p))
         for m in range(1,n//k+1) for p in partitions(m,m)]
        for k in lengths
    ]
    total_U = total_S = M = split_hits = nonsplit_hits = 0
    by_order = Counter()
    fusion = Counter()
    data = {}

    def visit(start, rem, c, det):
        nonlocal total_U, total_S, M, split_hits, nonsplit_hits
        if rem:
            for i in range(start,len(orbits)):
                if lengths[i] > rem:
                    break
                for cost,p,factor in options[i]:
                    if cost > rem:
                        break
                    data[i] = p
                    visit(i+1, rem-cost, c*factor, (det+sum(p)*dets[i])%L)
                del data[i]
            return

        assert U%c == 0
        size = U//c
        total_U += size
        if det:
            return
        total_S += size
        for j,t in enumerate((0,T,2*T)):
            if any(data.get(reflect[j][i]) != p for i,p in data.items()):
                continue
            if any(b%2 and m%2 for b,m in Counter(data.get(owner[t],())).items()):
                continue
            break
        else:
            return

        # A U-class splits into three S-classes iff every block size is
        # divisible by 3. Only one then meets the union of the three zH:
        # a conjugator g between two such lifts conjugates their binary
        # unipotent parts, so g^{-1} bar(g) centralizes one of those parts.
        # Its whole unitary centralizer has determinant 1 in the split case.
        s = 3 if all(b%3 == 0 for p in data.values() for b in p) else 1
        assert size%s == 0
        covered = size//s
        M += covered
        split_hits += (s == 3)
        nonsplit_hits += (s == 1)
        if n == 6:
            roots = [a for i in data for a in orbits[i]]
            odd = lcm(*(L//gcd(L,a-roots[0]) for a in roots))
            biggest = max(max(p) for p in data.values())
            order = odd * (1 << (biggest-1).bit_length())
            by_order[order] += covered
            invariant = all(data.get(shift[i]) == p for i,p in data.items())
            orbitlen = 1 if invariant else 3
            # If scalar multiplication preserves a split U-type, any
            # conjugator to its scalar multiple centralizes its unipotent part.
            class_size = Fraction(covered*orbitlen, 3)
            cent = G/class_size
            assert cent.denominator == 1
            fusion[order,int(cent)] += Fraction(1,orbitlen)

    visit(0,n,1,0)
    assert total_U == U and total_S == S and M%3 == 0
    D = (S-M)//3
    print("n, degree, |PSU|, projective D:", n,G//H,G,D)
    print("covered nonsplit/split U-types:", nonsplit_hits,split_hits)
    print("lifted M, |SU|:", M,S)
    print("delta, delta-89/325:", Fraction(D,G), Fraction(D,G)-Fraction(89,325))
    if n == 6:
        assert all(v.denominator == 1 for v in fusion.values())
        assert sum(int(v)*(G//c) for (o,c),v in fusion.items()) == M//3
        print("covered PSU class fusion signature (order,centralizer,count):",
              sorted((o,c,int(v)) for (o,c),v in fusion.items()))
        print("covered PSU elements by order:", sorted((o,v//3) for o,v in by_order.items()))

for n in (6,12):
    test(n)
print("local GAP executable for independent character-table comparison:", which("gap"))
```
