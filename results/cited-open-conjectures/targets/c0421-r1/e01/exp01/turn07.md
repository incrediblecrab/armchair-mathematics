```python
from fractions import Fraction
from math import comb, isqrt

def coeff(r):
    # Descending coefficients of 2^r Q_r from Rodrigues' formula.
    return [(-1)**j * comb(r, j) * comb(2*r-2*j, r)
            for j in range(r//2+1)]

def squareclass(x):
    x = Fraction(x)
    n = x.numerator * x.denominator
    d = 2
    while d*d <= n:
        while n % (d*d) == 0:
            n //= d*d
        d += 1
    return n

chars = {}
for r in (4, 5):
    A, B, C = coeff(r)
    disc, norm = B*B-4*A*C, Fraction(C, A)
    chars[r] = tuple(squareclass(x) for x in (disc, norm, disc*norm))
print("quadratic characters (pair swap, pair-sign product, orientation):", chars)
assert chars[4][2] == 14
assert (chars[4][0], chars[5][2], squareclass(chars[4][0]*chars[5][2])) == (30, 6, 5)

for ell, p in [(3,5), (3,7), (3,29), (5,47), (5,337),
               (7,239), (7,12671), (7,12841)]:
    assert all(p%d for d in range(2, isqrt(p)+1))
    s, R, m = (ell-1)//2, ell-1, (p-1)//2
    squares = {i*i % p for i in range(m+1)}
    nr = sorted(set(range(p))-squares)
    assert len(nr) == m

    def ev(a, y):
        v = 0
        for t in a:
            v = (v*y+t) % p
        return v

    factors, prefix, seen = [], [], set()
    for r in range(2, R+1):
        a = coeff(r)
        roots = [y for y in range(p) if ev(a,y)==0]
        hits = [y for y in roots if y not in squares]
        k = r-s
        assert len(hits) == (k if k>0 and k%2 else 0)
        assert not seen.intersection(roots) and 0 not in roots
        seen.update(roots)
        if hits:
            prefix.append((r,hits))
        if len(roots) == len(a)-1:
            factors.append(sorted([2]*len(hits)+[1]*(2*(len(roots)-len(hits)))))
        else:
            # Irreducible quadratic Q: a root in F_{p^2} is a nonsquare
            # iff its norm is a nonsquare in F_p, giving an irreducible quartic.
            assert len(a)==3 and not roots and a[-1]*pow(a[0],-1,p)%p not in squares
            factors.append([4])
    assert sum(len(h) for _,h in prefix) == ((s+1)//2)**2

    full = None
    if p <= 337:
        mult = dict.fromkeys(nr, 0)
        products = dict.fromkeys(nr, 1)
        for r in range(m+1):
            a, scale = coeff(r), pow(2,-r,p)
            for y in nr:
                v = ev(a,y)*scale % p
                mult[y] += (v==0)
                products[y] = products[y]*v % p
        I, U = sum(mult.values()), sum(v==0 for v in mult.values())
        full = (I, I-m+U, U)
        c = next(y for y in nr if products[y])
    else:
        c = 7

    assert pow(c,m,p)==p-1
    prev, cur, value = 1, 1, 1
    for r in range(1,m):
        prev, cur = cur, (((2*r+1)*(c if r%2 else 1)*cur-r*prev)
                          *pow(r+1,-1,p)) % p
        value = value*cur % p
    assert value and (full is None or value==products[c])
    print("ell,p:",ell,p,"nonzero P factor degrees:",factors,
          "prefix hits:",prefix,"full (I,W,U):",full,"(c,product):",(c,value),
          flush=True)
```
