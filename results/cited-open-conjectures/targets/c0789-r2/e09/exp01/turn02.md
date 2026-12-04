```python
from collections import Counter, defaultdict
from math import comb, prod
import sympy as sp

def rotations(x):
    return [x[i:] + x[:i] for i in range(len(x))]

def corr(x, y):
    p = len(x)
    return tuple(sum(x[i]*y[(i+t) % p] for i in range(p)) for t in range(p))

def emin(w, n):
    q, r = divmod(w, n)
    return (n-r)*q*q + r*(q+1)**2

def profiles(p, w, budget):
    def rec(left, n, e, prefix):
        if not n:
            if left == 0 and e >= 0:
                yield prefix
            return
        if left > n*(77//p) or emin(left, n) > e:
            return
        for a in range(min(left, 77//p)+1):
            yield from rec(left-a, n-1, e-a*a, prefix+(a,))
    out = defaultdict(list)
    for x in rec(w, p, budget, ()):
        if x == min(rotations(x)):
            out[corr(x, x)[:p//2+1]].append(x)
    return out

def extendible(p):
    b = 2*(77//p)
    target = (16+b,) + (b,)*(p//2)
    L = profiles(p, 11, target[0]-emin(7, p))
    S = profiles(p, 7, target[0]-emin(11, p))
    goodL, goodS = set(), set()
    for u, large in L.items():
        small = S.get(tuple(a-c for a,c in zip(target,u)), ())
        by_cross = defaultdict(list)
        for a in large:
            for c in small:
                by_cross[min(rotations(corr(a,c)))].append((a,c))
        for key, pairs in by_cross.items():
            partner = min(rotations(tuple(b-key[(-t) % p] for t in range(p))))
            if partner in by_cross:
                goodL.update(a for a,c in pairs)
                goodS.update(c for a,c in pairs)
    return goodL, goodS

L7, _ = extendible(7)
_, S11 = extendible(11)

# A primitive-character Gram matrix M obeys adj(M) = lambda M*,
# lambda = det(M)/16. Check whether a size-7 block could vanish at
# any prime above 2, the only possible denominator primes of lambda.
X = sp.symbols("X")
phi = sp.cyclotomic_poly(77, X)
print("degrees of primitive factors mod 2:",
      [(sp.degree(f,X), e) for f,e in sp.factor_list(phi, modulus=2)[1]])
print("degree of an order-11 root over F8:", sp.n_order(8,11))

def rem2(mask, f):
    while mask.bit_length() >= f.bit_length():
        mask ^= f << (mask.bit_length()-f.bit_length())
    return mask

# In CRT coordinates (i mod 7,j mod 11), write each column as a
# 7-bit mask. At a primitive root in characteristic two, the 11 mask
# residues in F8 must all be equal: Phi_11 is irreducible over F8.
total = sum(len(set(rotations(x)))*prod(comb(7,a) for a in x) for x in S11)
print("binary size-7 lifts of extendible mod-11 profiles:", total)
for f in (0b1011, 0b1101):
    N = Counter((m.bit_count(), rem2(m,f)) for m in range(128))
    killed = sum(len(set(rotations(x))) *
                 sum(prod(N[a,h] for a in x) for h in range(8)) for x in S11)
    print("order-7 factor", bin(f), "lifts vanishing at primitive character mod 2:", killed)
    assert killed == 0

# Thus lambda is integral, with every complex conjugate of modulus 1:
# lambda = +/- zeta_77^t. Depending on the sign, the sum of two
# size-7 blocks or the sum of two size-11 blocks (one reflected and
# shifted) must vanish at the primitive character.
for p, q, weight, pool in ((11,7,7,S11), (7,11,11,L7)):
    P = sp.Poly(phi, X, modulus=q)
    H = sp.Poly(sp.cyclotomic_poly(p,X), X, modulus=q)
    assert P == H**(q-1)
    # Reduction mod q forces the p projected multiplicities of the sum
    # to be congruent. Their total is 2*weight, divisible by q, hence
    # each must be zero mod q. Any shift/reflection preserves the bound.
    hist = Counter()
    for x in pool:
        partner_min = sum((-a) % q for a in x)
        hist[partner_min] += len(set(rotations(x)))
    print("weight", weight, "projection mod", p,
          "labeled profiles by minimum required partner weight:", sorted(hist.items()),
          "profiles permitting actual partner weight:", sum(n for k,n in hist.items() if k <= weight))
    assert min(hist) > weight
```
