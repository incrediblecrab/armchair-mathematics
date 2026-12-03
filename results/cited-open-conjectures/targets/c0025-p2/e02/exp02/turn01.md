```python
from collections import Counter
from fractions import Fraction as F
from functools import cache
from math import prod

# A restricted quadratic space has polar rank 2a and radical dimension r.
# e=0 means Q is nonzero on the radical; otherwise e is the quotient sign.
def dim(T):
    a, r, e = T
    return 2*a + r

def sp(a):
    return 2**(a*a) * prod(4**i - 1 for i in range(1, a+1))

def aut(T):
    a, r, e = T
    gl = prod(2**r - 2**i for i in range(r))
    if e == 0:
        return (gl // (2**r - 1)) * sp(a) * 2**(2*a*(r-1))
    orth = (2 * 2**(a*(a-1)) * (2**a-e)
            * prod(4**i-1 for i in range(1, a))) if a else 1
    return gl * orth * 2**(2*a*r)

@cache
def hyperplanes(T):
    a, r, e = T
    d = dim(T)
    mask = 2**a - 1
    w = []
    for v in range(2**d):
        x, y, z = v & mask, (v >> a) & mask, v >> (2*a)
        q = (x & y).bit_count()
        if e == -1:
            q ^= (x ^ y) & 1
        if e == 0:
            q ^= z & 1
        w.append((-1)**(q & 1))

    # Walsh sums: (w[0]+w[f])/2 is the signed zero count on ker(f).
    h = 1
    while h < len(w):
        for i in range(0, len(w), 2*h):
            for j in range(i, i+h):
                u, v = w[j], w[j+h]
                w[j], w[j+h] = u+v, u-v
        h *= 2

    counts = Counter()
    for f in range(1, 2**d):
        # The polar rank drops by two iff f annihilates the radical.
        b = a - int((f >> (2*a)) == 0)
        s = d-1-2*b
        t = w[0] + w[f]
        assert b >= 0 and s >= 0
        assert abs(t) == 2**(1+b+s) if t else s > 0
        counts[b, s, (t > 0)-(t < 0)] += 1
    return counts

@cache
def subspaces(S):
    counts = Counter({S: 1})
    for U, c in hyperplanes(S).items():
        for T, n in subspaces(U).items():
            counts[T] += c*n
    for T in counts:
        if T != S:
            # Every T-subspace lies in this many hyperplanes of S.
            k = 2**(dim(S)-dim(T)) - 1
            counts[T], rem = divmod(counts[T], k)
            assert rem == 0
    return counts

def sign_masses(m, e):
    V = (m, 0, e)
    p = {}
    for T in sorted(subspaces(V), key=dim, reverse=True):
        # Witt extension: O(V) is transitive on isometric embeddings of T.
        # Thus E[# T-subspaces in Fix(h)] = 1/|Aut(T)|, for uniform h in O(V).
        p[T] = F(1, aut(T)) - sum(prob * subspaces(S)[T]
                                    for S, prob in p.items())
        assert p[T] >= 0 and (aut(V)*p[T]).denominator == 1
    assert sum(p.values()) == 1

    only = both = F(0)
    for (a, r, t), prob in p.items():
        total = 2**(2*a+r)
        same = (total + t*2**(a+r)) // 2
        # A fixed refinement of sign e has been marked. Unmark it by
        # dividing by the number of fixed refinements of that same sign.
        if same == total:
            only += prob / same
        else:
            both += prob / same
    return only, both

bound = F(89, 325)
for m in range(3, 7):
    G = sp(m)
    po, pb = sign_masses(m, +1)
    mo, mb = sign_masses(m, -1)
    neither = 1-po-mo-pb
    assert pb == mb and neither == 0
    dp, dm = 1-po-pb, 1-mo-mb
    assert (dp, dm) == (mo, po)
    if m == 3:
        assert (dp, dm) == (F(3355, 10368), F(4321, 13440))
    print(f"m={m} |G|={G} both={G*pb} neither={G*neither}")
    for name, e, delta in [("plus", 1, dp), ("minus", -1, dm)]:
        degree = 2**(m-1)*(2**m+e)
        D = G*delta
        assert D.denominator == 1
        print(f"  {name}: degree={degree} D={D} delta={delta}"
              f" (~{float(delta):.10f}) 325D-89|G|={325*D-89*G}"
              f" violation={delta < bound}")
```
