```python
from collections import Counter
from fractions import Fraction as Q
from itertools import product
from math import factorial, gcd, lcm, prod

target = Q(89, 325)

def partitions(n, lo=1):
    if n == 0:
        yield ()
    for k in range(lo, n + 1):
        for r in partitions(n - k, k):
            yield (k,) + r

def weight(lam):
    return Q(2, prod(k**v * factorial(v) for k, v in Counter(lam).items()))

# Simplify the Ly certificate: only the order-11 odd fixers need a correction.
Ly = 2**8 * 3**7 * 5**6 * 7 * 11 * 31 * 37 * 67
even = oddH = w11 = Q(0)
for lam in partitions(11):
    if (11 - len(lam)) % 2:
        continue
    m, w = lcm(*lam), weight(lam)
    if m % 2:
        even += w/2
        oddH += w/2
        if m == 11:
            w11 += w/2
    else:
        transpositions = sum(k//2 for k in lam if (m//k) % 2)
        if transpositions % 4 == 2:
            even += w
r = (Ly//110) % 11
assert r == 3 and w11 == Q(1,11)
lb = 1 - even - oddH + w11*(1-Q(1,r))
print("Ly compact certificate: even(G), odd(H), order11(H), lower, excess:",
      even, oddH, w11, lb, lb-target)

# Try to eliminate any dependence on the choice of extension of A9 by E.
# Independently allow BOTH central signs over EVERY quotient class, then
# impose only Frobenius divisibility in G and in H.
def parity(x):
    return x.bit_count() & 1

U = [x for x in range(512) if not parity(x)]
pairs = []
while len(U) > 1:
    a = next(x for x in U if x and x.bit_count() % 4 == 0)
    b = next(x for x in U if x.bit_count() % 4 == 0 and parity(a & x))
    pairs.append((a,b))
    U = [x for x in U if not parity(x&a) and not parity(x&b)]

def cliff(x,s):
    t = 0
    for i in range(16):
        if (s>>i)&1:
            for j,(a,b) in enumerate(pairs):
                if parity(x & (a if (i>>j)&1 else b)):
                    t ^= 1 << (i^(1<<j))
    return t

def module(lam,swap,natural):
    perm = list(range(9))
    if swap:
        perm[0],perm[1] = 1,0
    words = []
    k = 0
    for n in lam:
        words += [(1<<perm[k])|(1<<perm[k+j]) for j in range(1,n)]
        k += n
    cols = []
    if natural:
        for x in [a for a,b in pairs]+[b for a,b in reversed(pairs)]:
            for v in words:
                if parity(x&v):
                    x ^= v
            cols.append(sum((parity(x&b)<<i) | (parity(x&a)<<(7-i))
                            for i,(a,b) in enumerate(pairs)))
    else:
        basis = [i for i in range(16) if not parity(i)]
        for i in basis:
            s = 1<<i
            for v in words:
                s = cliff(v,s)
            cols.append(sum(((s>>j)&1)<<k for k,j in enumerate(basis)))
    M = [0]
    for v in cols:
        M += [x^v for x in M]
    return M

rev = [int(f"{x:08b}"[::-1],2) for x in range(256)]
def c(v,w):
    return parity(rev[v&240]&w)
def mul(v,w):
    return v ^ w ^ (c(v,w)<<8)

def options(M,m,coset_count):
    assert all(c(v,v)==c(M[v],M[v]) for v in range(256))
    A = [0]
    for i in range(8):
        A += [mul(x,M[1<<i]) for x in A]
    A += [x^256 for x in A]
    B = list(range(512))
    for _ in range(m):
        B = [A[x] for x in B]
    e0, = [v for v in range(256) if all(
        B[1<<i] == ((1<<i)^(((rev[v]>>i)&1)<<8)) for i in range(8))]
    ev = [0,0]
    hist = [Counter(),Counter()]
    for e in range(512):
        v,p = e,0
        for _ in range(m):
            p = mul(p,v)
            v = A[v]
        for j in (0,1):
            y = mul(p,e0)^(j<<8)
            order = 4 if c(y,y) else 2 if y else 1
            ev[j] += coset_count * int(y == 256 or order == 4)
            hist[j][m*order] += coset_count
    return list({(n,tuple(sorted(h.items()))) for n,h in zip(ev,hist)})

A9 = factorial(9)//2
H = 512*A9
for natural in (False,True):
    choices = []
    for lam in partitions(9):
        if (9-len(lam))%2:
            continue
        split = int(len(set(lam))==len(lam) and all(k%2 for k in lam))
        count = A9*weight(lam)/(1+split)
        assert count.denominator == 1
        for swap in range(1+split):
            choices.append(options(module(lam,swap,natural),lcm(*lam),int(count)))
    exponent = lcm(*(o for row in choices for _,hist in row for o,n in hist))
    divisors = [d for d in range(1,exponent+1) if exponent%d==0]
    admissible = set()
    for selected in product(*choices):
        ev = Q(sum(n for n,h in selected),H)
        if (32768*ev).denominator != 1:
            continue
        hist = Counter()
        for _,h in selected:
            hist.update(dict(h))
        assert sum(hist.values()) == H
        if any(sum(n for o,n in hist.items() if d%o==0)%gcd(H,d)
               for d in divisors):
            continue
        oddH = Q(sum(n for o,n in hist.items() if o%2),H)
        w7 = Q(hist[7],H)
        # One H-class of elements of order 7. A Sylow 7-subgroup of
        # Th has order 49 and is abelian, while |C_H(7)|=56.
        # Consequently the number of involutions fixed by a 7-element
        # is a multiple of 7: it equals |C_G(7)|/56.
        assert w7 == Q(1,56)
        admissible.add((ev,oddH,1-ev-oddH+w7*Q(6,7)))
    assert admissible
    print("Th", "deleted" if natural else "half-spin",
          "independent-sign triples (even(G), odd(H), lower bound):")
    for e,o,b in sorted(admissible):
        print(e,o,b,"excess",b-target)
    # The previous run also computed the actual two central-twist options.
    twist_even = [Q(n,32768) for n in
                  ((14059,13483) if natural else (12651,18731))]
    for e in twist_even:
        o, = {o for a,o,b in admissible if a==e}
        b = 1-e-o+Q(1,56)*Q(6,7)
        print("Th compact twist certificate:",e,o,b,"excess",b-target)
```
