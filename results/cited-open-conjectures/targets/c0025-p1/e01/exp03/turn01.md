```python
from collections import Counter
from fractions import Fraction
from functools import cache
from math import prod

# Type (s,r,e): polar rank 2s, radical dimension r, Gauss-sum sign e.
# e=0 means Q is nonzero on the radical.
def dim(T):
    s, r, e = T
    return 2*s + r

def zeros(T):
    s, r, e = T
    return (2**dim(T) + e*2**(s+r)) // 2

def exact_div(a, b):
    q, rem = divmod(a, b)
    assert rem == 0, (a, b)
    return q

def sp(s):
    return 2**(s*s) * prod(4**i-1 for i in range(1, s+1))

@cache
def orth(T):
    s, r, e = T
    gl = prod(2**r - 2**i for i in range(r))
    polar_group = gl * 2**(2*s*r) * sp(s)
    orbit = ((2**r-1)*4**s if e == 0 else (4**s + e*2**s)//2)
    return exact_div(polar_group, orbit)

@cache
def hyperplanes(T):
    s, r, e = T
    mask = 2**s - 1
    counts = Counter()
    # Canonical Q(x,y,z)=x.y + [e=-1](x_0+y_0) + [e=0]z_0.
    # For L=(a,b,c), the Gauss sum on ker L is (W(0)+W(L))/2.
    for L in range(1, 2**dim(T)):
        a, b, c = L & mask, (L >> s) & mask, L >> (2*s)
        w = 0
        if c == int(e == 0):
            parity = ((a ^ int(e == -1)) & (b ^ int(e == -1))).bit_count() % 2
            w = (1-2*parity) * 2**(s+r)
        total = (e*2**(s+r) + w)//2
        ss = s if c else s-1
        rr = dim(T)-1-2*ss
        ee = (total > 0) - (total < 0)
        assert ss >= 0 and rr >= 0 and total == ee*2**(ss+rr)
        counts[ss, rr, ee] += 1
    return counts

@cache
def subspaces(T):
    counts = Counter()
    for H, multiplicity in hyperplanes(T).items():
        for U, n in subspaces(H).items():
            counts[U] += multiplicity*n
    for U in counts:
        counts[U] = exact_div(counts[U], 2**(dim(T)-dim(U))-1)
    counts[T] = 1
    return counts

def experiment(m, sign):
    V = (m, 0, sign)
    h = orth(V)
    degree = exact_div(sp(m), h)
    assert degree == zeros(V)
    fixed = {}
    for U in sorted(subspaces(V), key=dim, reverse=True):
        # Witt extension: exactly h/|O(U)| pairs (g, pointwise-fixed U-copy).
        fixed[U] = exact_div(h, orth(U)) - sum(
            n*subspaces(T)[U] for T, n in fixed.items()
        )
    assert min(fixed.values()) >= 0 and sum(fixed.values()) == h
    hist = Counter()
    for T, n in fixed.items():
        hist[zeros(T)] += n
    assert sum(k*n for k, n in hist.items()) == 2*h
    # Count (g, fixed refinement) pairs, dividing by the multiplicity k.
    D = sp(m) - sum(exact_div(degree*n, k) for k, n in hist.items())
    delta = Fraction(D, sp(m))
    if (m, sign) == (3, -1):
        assert delta == Fraction(4321, 13440)
    print(f"m={m} sign={sign:+} degree={degree} |G|={sp(m)} D={D} "
          f"delta={delta} ({float(delta):.10f}) "
          f"delta-89/325={delta-Fraction(89,325)}", flush=True)

for m in (3, 4, 5, 8):
    for sign in (-1, 1):
        experiment(m, sign)
```
