```python
from collections import Counter
from fractions import Fraction
from functools import cache
from math import prod

# Independently recover the full distribution of W = ker(g-I) in O(V).
# A type (a,r,s) has polar rank 2a and radical dimension r.
# s=0 means Q is nonzero on the radical; otherwise s is the quotient sign.
def dim(T):
    a, r, s = T
    return 2*a + r

@cache
def qvalues(T):
    a, r, s = T
    pairs = sum(1 << (2*i) for i in range(a))
    linear = 3 if s == -1 else (1 << (2*a) if s == 0 else 0)
    return tuple(((x & (x >> 1) & pairs).bit_count() +
                  (x & linear).bit_count()) % 2 for x in range(1 << dim(T)))

@cache
def hyperplanes(T):
    n = dim(T)
    q = qvalues(T)
    counts = Counter()
    for h in range(1, 1 << n):
        p = h & -h
        basis = [e ^ (p if h & e else 0) for i in range(n)
                 if (e := 1 << i) != p]
        piv = {}
        for u in basis:
            row = sum((q[u ^ v] ^ q[u] ^ q[v]) << j for j, v in enumerate(basis))
            while row:
                k = row.bit_length() - 1
                if k not in piv:
                    piv[k] = row
                    break
                row ^= piv[k]
        assert len(piv) % 2 == 0
        a = len(piv) // 2
        imbalance = sum(1 - 2*q[x] for x in range(1 << n)
                        if (x & h).bit_count() % 2 == 0)
        assert imbalance == 0 or abs(imbalance) == 1 << (n-1-a)
        s = (imbalance > 0) - (imbalance < 0)
        counts[a, n-1-2*a, s] += 1
    return counts

@cache
def subspaces(T):
    n = dim(T)
    counts = Counter()
    for H, h in hyperplanes(T).items():
        for U, u in subspaces(H).items():
            counts[U] += h*u
    for U in counts:
        # Every U is in exactly this many hyperplanes of T.
        d = (1 << (n-dim(U))) - 1
        assert counts[U] % d == 0
        counts[U] //= d
    counts[T] = 1
    return counts

def isometry_order(T):
    a, r, s = T
    gl = prod(2**r - 2**j for j in range(r))
    if s == 0:
        sp = 2**(a*a) * prod(4**j - 1 for j in range(1, a+1))
        return sp * (gl // (2**r-1)) * 2**(2*a*(r-1))
    orth = (2 * 2**(a*(a-1)) * (2**a-s) * prod(4**j-1 for j in range(1, a))
            if a else 1)
    return orth * gl * 2**(2*a*r)

previous_D0 = {(4,1): 73056256, (4,-1): 82796544,
               (5,1): 9856132055040, (5,-1): 10492011610112}
for m in (4, 5):
    for sign in (1, -1):
        V = (m, 0, sign)
        order = isometry_order(V)
        omega = order // 2
        exact = {}
        for T in sorted(subspaces(V), key=dim, reverse=True):
            # Witt extension: O(V) is transitive on isometric embeddings of T.
            # Thus (# copies of T)*(# isometries fixing a copy pointwise)
            # equals |O(V)| / |Isom(T)|.
            aut = isometry_order(T)
            assert order % aut == 0
            exact[T] = order//aut - sum(h*subspaces(S)[T] for S, h in exact.items())
            assert exact[T] >= 0
        even = {T: h for T, h in exact.items() if dim(T) % 2 == 0}
        assert sum(exact.values()) == order and sum(even.values()) == omega
        assert exact[V] == 1 and even[0,0,1] == previous_D0[m,sign]
        assert sum(h*sum(qvalues(T)) for T, h in even.items()) == omega
        # Derangement iff Q vanishes identically on W, including W=0.
        by_dim = {dim(T): h for T, h in even.items() if not any(qvalues(T))}
        D = sum(by_dim.values())
        print("m, sign, degree, |Omega|:", m, sign, sum(qvalues(V)), omega)
        print("derangements by fixed-space dimension:", sorted(by_dim.items()))
        print("D, delta, 325D-89|Omega|:", D, Fraction(D, omega), 325*D-89*omega)
```
