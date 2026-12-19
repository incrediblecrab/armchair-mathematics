```python
from fractions import Fraction
from functools import cache
from math import prod

@cache
def gl(k):
    return prod(2**k - 2**i for i in range(k))

@cache
def sp(b):
    return 2**(b*b) * prod(4**i - 1 for i in range(1, b+1))

@cache
def gb(n, k):
    return (prod(2**n - 2**i for i in range(k)) // gl(k)
            if 0 <= k <= n else 0)

def tri(k):
    return k*(k+1)//2

@cache
def emb(s, k):
    # Number of labelled quadratic forms on k coordinates embeddable
    # in a nonsingular minus space of dimension 2s (s>=1).
    if k > 2*s:
        return 0
    ans = 0
    for b in range(k//2+1):
        r = k-2*b
        if b+r > s:
            continue
        polar = gb(k,r) * (gl(2*b)//sp(b))
        plus = (4**b+2**b)//2
        minus = (4**b-2**b)//2
        # A nonzero restriction to the radical allows either choice of
        # complement sign. A zero restriction requires r singular vectors
        # in the complement, costing one extra Witt index for plus type.
        ans += polar * ((2**r-1)*4**b + minus + (b+r < s)*plus)
    return ans

@cache
def rankmat(u, j, a):
    return gb(u,a)*gb(j,a)*gl(a)

def exact(m):
    masses = []
    for u in range(m):
        p = Fraction()
        for j in range(2*m-u+1):
            # Mark a basis of a totally singular U and j further vectors.
            # Cross-pairings have rank a, splitting off a hyperbolic
            # planes. Pair the remaining u-a singular radical vectors
            # with external partners. The residual j-a coordinates must
            # then embed in minus dimension 2(m-u); their form is the
            # restriction to the kernel of the cross-pairing matrix.
            forms = sum(rankmat(u,j,a) * 2**(tri(j)-tri(j-a))
                        * emb(m-u,j-a) for a in range(min(u,j)+1))
            if u+j < m:
                assert forms == 2**(u*j+tri(j))
            # Witt extension gives one orbit per realizable labelled form.
            # Divide by adapted bases per flag and invert U <= T <= Fix(h).
            p += Fraction((-1)**j * 2**(j*(j-1)//2) * forms,
                          gl(u)*gl(j)*2**(u*j))
        masses.append(p)
    K = sp(m)//(2**(m-1)*(2**m-1))
    assert all(p >= 0 and (K*p).denominator == 1 for p in masses)
    return sum(p/2**u for u,p in enumerate(masses)), [int(K*p) for p in masses]

for m in (3,4,5,8,16,32):
    d, counts = exact(m)
    if m == 4:
        assert counts == [82796544,82801152,13777344,514080]
        assert d == Fraction(3547381,10967040)
    if m == 8:
        assert d == Fraction(1124946861611093425157874724669,
                             3477838674475140544645300224000)
    if m >= 5:
        assert d >= Fraction(1189,3780)
    print("m =",m,"degree =",2**(m-1)*(2**m+1),
          "floor(10^18 delta) =",int(10**18*d),
          "above 89/325 =",d > Fraction(89,325),flush=True)
    if m <= 8:
        print("delta =",d,"derangements =",sp(m)*d,
              "out of",sp(m),flush=True)
```
