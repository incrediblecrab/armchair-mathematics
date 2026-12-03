```python
from fractions import Fraction
from math import prod

q = 4

def gl(r):
    return prod(q**r - q**i for i in range(r))

def sp(a):
    return q**(a*a) * prod(q**(2*i) - 1 for i in range(1, a+1))

def orth(a, s):
    if a == 0:
        assert s == 1
        return 1
    return 2 * q**(a*(a-1)) * (q**a - s) * prod(
        q**(2*i) - 1 for i in range(1, a))

def gaussian(n, k):
    return prod(q**n - q**i for i in range(k)) // gl(k)

def mobius(d):
    return (-1)**d * q**(d*(d-1)//2)

def singular_counts(a, s, b):
    # A zero radical of dimension b, plus an even quadric of sign s,
    # or (s=0) a parabolic quadric of dimension 2a+1.
    base = [1]
    for j in range(1, a+1):
        t = a-j+1
        v = q**(2*t)-1 if s == 0 else (q**t-s)*(q**(t-1)+s)
        num, den = base[-1]*v, q**j-1
        assert num % den == 0
        base.append(num//den)
    counts = [0]*(a+b+1)
    for i in range(b+1):
        for j, c in enumerate(base):
            counts[i+j] += gaussian(b, i)*c*q**(j*(b-i))
    return counts

def subspace_types(m, ambient):
    for a in range(m+1):
        for r in range(m-a+1):
            # Polar radical of dimension r, with Q zero on it.
            for s in ((1, -1) if a else (1,)):
                if a+r == m and s != ambient:
                    continue
                aut = orth(a, s)*gl(r)*q**(2*a*r)
                yield 2*a+r, aut, singular_counts(a, s, r)
            # Q nonzero on the polar radical: its singular kernel has dim r-1.
            if r:
                aut = sp(a)*gl(r-1)*q**((2*a+1)*(r-1))
                yield 2*a+r, aut, singular_counts(a, 0, r-1)

def compute(m, target):
    H = orth(m, -target)
    exact_singular = [Fraction(0) for _ in range(m+1)]
    exact_all = [Fraction(0) for _ in range(2*m+1)]
    # For one H-orbit of U, the expected number of U fixed pointwise
    # is 1/|Isom(U)| by Witt extension and orbit-stabilizer.
    # Invert S <= U <= Fix(h) to count Fix(h) = S exactly.
    for n, aut, counts in subspace_types(m, -target):
        for k, c in enumerate(counts):
            exact_singular[k] += Fraction(c*mobius(n-k), aut)
        for k in range(n+1):
            exact_all[k] += Fraction(gaussian(n, k)*mobius(n-k), aut)
    assert sum(exact_all) == 1 and exact_all[-1] == Fraction(1, H)
    assert all(x >= 0 and (x*H).denominator == 1 for x in exact_all)
    assert all(0 <= x <= exact_all[k] and (x*H).denominator == 1
               for k, x in enumerate(exact_singular))
    assert exact_singular[0] == exact_all[0]
    delta = sum(x/q**k for k, x in enumerate(exact_singular))
    degree = q**m*(q**m+target)//2
    G = sp(m)
    D = delta*G
    assert D.denominator == 1 and G == degree*orth(m, target)
    if (m, target) == (2, -1):
        assert delta == Fraction(23063, 57600), delta
    print("m", m, "target", "+" if target == 1 else "-", "degree", degree,
          "H_opposite", H, "singular_fix_counts",
          [int(H*x) for x in exact_singular])
    print("delta", delta, "|G|", G, "D", int(D), "325D-89|G|", int(325*D-89*G))

compute(2, -1)
for m in (3, 4):
    for target in (1, -1):
        compute(m, target)
```
