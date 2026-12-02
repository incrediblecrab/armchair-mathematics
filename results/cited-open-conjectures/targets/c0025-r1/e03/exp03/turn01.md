```python
from collections import Counter
from fractions import Fraction
from functools import cache
from math import prod

# Type (s,r,e): polar rank 2s, radical dimension r.  e=0 means Q
# is nonzero on the radical; otherwise e is the sign on the quotient.
def dim(T):
    s, r, e = T
    return 2*s + r

def zeros(T):
    s, r, e = T
    return ((1 << (2*s+r)) + e*(1 << (s+r))) // 2

def sp(s):
    return (1 << (s*s)) * prod((1 << (2*i))-1 for i in range(1, s+1))

def gl(r):
    return prod((1 << r)-(1 << i) for i in range(r))

def aut(T):
    s, r, e = T
    if e:
        orth = sp(s) // zeros((s, 0, e))
        return orth * gl(r) * (1 << (2*s*r))
    return sp(s) * (gl(r) // ((1 << r)-1)) * (1 << (2*s*(r-1)))

@cache
def hyperplanes(T):
    s, r, e = T
    d = dim(T)
    mask = (1 << s)-1
    singular = []
    for v in range(1 << d):
        q = (v & (v >> s) & mask).bit_count()
        if e == -1:
            q += (v & 1) + ((v >> s) & 1)
        elif e == 0:
            q += (v >> (2*s)) & 1
        if not (q & 1):
            singular.append(v)
    assert len(singular) == zeros(T)
    out = Counter()
    for b in range(1, 1 << d):
        # A hyperplane containing the radical loses two in polar rank.
        h = s if b >> (2*s) else s-1
        z = sum(not ((b & v).bit_count() & 1) for v in singular)
        bias = 2*z - (1 << (d-1))
        U = (h, d-1-2*h, (bias > 0) - (bias < 0))
        assert h >= 0 and zeros(U) == z
        out[U] += 1
    return out

@cache
def subspaces(T):
    counts = Counter()
    for H, multiplicity in hyperplanes(T).items():
        for U, n in subspaces(H).items():
            counts[U] += multiplicity*n
    for U in counts:
        # Every U is in exactly this many hyperplanes of T.
        k = (1 << (dim(T)-dim(U)))-1
        assert counts[U] % k == 0
        counts[U] //= k
    counts[T] = 1
    return counts

def stabilizer_hist(m, sign):
    V = (m, 0, sign)
    size = aut(V)
    exact = {}
    hist = Counter()
    for U in sorted(subspaces(V), key=dim, reverse=True):
        # Witt extension: embeddings U -> V form one O(V)-orbit.
        # Thus sum_h #{U-copies fixed pointwise by h} = |O(V)|/|Aut(U)|.
        n, rem = divmod(size, aut(U))
        assert rem == 0
        n -= sum(a*subspaces(W).get(U, 0) for W, a in exact.items())
        assert n >= 0
        exact[U] = n
        z, o = zeros(U), (1 << dim(U))-zeros(U)
        if n:
            hist[(z, o) if sign == 1 else (o, z)] += n
    assert sum(hist.values()) == size
    return hist

for m in (3, 4, 5):
    order = sp(m)
    degrees = [zeros((m, 0, e)) for e in (1, -1)]
    H = [stabilizer_hist(m, e) for e in (1, -1)]
    joint = {}
    for pair in H[0].keys() | H[1].keys():
        counts = []
        for i, f in enumerate(pair):
            if f:
                # Count (element, fixed form of type i), then divide by f.
                n, rem = divmod(degrees[i]*H[i][pair], f)
                assert rem == 0
                counts.append(n)
            else:
                assert H[i][pair] == 0
        assert counts and len(set(counts)) == 1
        joint[pair] = counts[0]
    assert sum(joint.values()) == order and joint[tuple(degrees)] == 1
    print("m =", m, "|G| =", order)
    for i, label in enumerate(("+", "-")):
        incidence = sum(pair[i]*n for pair, n in joint.items())
        assert incidence == order
        zero_bins = sorted((pair, n) for pair, n in joint.items() if not pair[i])
        D = sum(n for pair, n in zero_bins)
        delta = Fraction(D, order)
        if m == 3:
            assert delta == (Fraction(3355, 10368), Fraction(4321, 13440))[i]
        print(label, "degree", degrees[i], "fixed-incidence sum", incidence,
              "D", D, "delta", delta, "325D-89|G|", 325*D-89*order)
        if 325*D < 89*order:
            print("zero fixed-count bins ((F_plus,F_minus), elements):", zero_bins)
```
