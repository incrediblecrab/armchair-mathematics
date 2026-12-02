```python
from collections import Counter
from dataclasses import dataclass
from fractions import Fraction
from itertools import product
from math import prod

import numpy as np
from scipy.linalg import block_diag
from sympy import Poly, symbols

x = symbols("x")
def I(n):
    return np.eye(n, dtype=int)

def echelon(A):
    A = A.copy() % 3
    piv = []
    for j in range(A.shape[1]):
        i = len(piv)
        nz = np.flatnonzero(A[i:, j])
        if not len(nz):
            continue
        k = i + int(nz[0])
        A[[i, k]] = A[[k, i]]
        A[i] = A[i] * A[i, j] % 3
        v = A[:, j].copy()
        v[i] = 0
        A = (A - v[:, None] * A[i]) % 3
        piv.append(j)
    return A, piv

def kernel(A):
    R, p = echelon(A)
    f = [j for j in range(A.shape[1]) if j not in p]
    E = np.zeros((len(f), A.shape[1]), dtype=int)
    E[:, f] = I(len(f))
    if p and f:
        E[:, p] = -R[:len(p), f].T % 3
    return E

def det(A):
    A = A.copy() % 3
    d = 1
    for i in range(len(A)):
        nz = np.flatnonzero(A[i:, i])
        if not len(nz):
            return 0
        k = i + int(nz[0])
        if k != i:
            A[[i, k]] = A[[k, i]]
            d = -d
        a = int(A[i, i])
        d = d * a % 3
        A[i+1:] = (A[i+1:] - a * A[i+1:, i:i+1] * A[i]) % 3
    return d % 3

def parts(n, lo=1):
    if n == 0:
        yield ()
    for s in range(lo, n + 1):
        for rest in parts(n - s, s):
            yield (s,) + rest

def sp(n):
    r = n // 2
    return 3**(r*r) * prod(3**(2*i) - 1 for i in range(1, r+1))

def orth(n, disc):
    if not n:
        return 1
    r = n // 2
    if n % 2:
        return 2 * sp(2*r)
    eps = 1 if (-1)**r * disc % 3 == 1 else -1
    return 2 * 3**(r*(r-1)) * (3**r-eps) * prod(
        3**(2*i)-1 for i in range(1, r))

def grid(n):
    if not n:
        return np.zeros((1, 0), dtype=int)
    return np.indices((3,)*n, dtype=int).reshape(n, -1).T

def fixed(A, H, e):
    E = kernel(A - e*I(len(A)))
    V = grid(len(E))
    q = np.sum((V @ (E @ H @ E.T % 3)) * V, axis=1) % 3
    c = np.bincount(q, minlength=3)
    assert c[1] % 2 == c[2] % 2 == 0
    return int(c[1]//2), int(c[2]//2)

@dataclass(frozen=True)
class Row:
    n: int
    disc: int
    spin: int
    central: int
    wide: bool  # Centralizer has an element of nonsquare spinor norm.
    f1: int
    f2: int
    label: tuple

empty = Row(0, 1, 1, 1, False, 0, 0, ())

def join(a, b):
    return Row(a.n+b.n, a.disc*b.disc % 3, a.spin*b.spin % 3,
               a.central*b.central, a.wide or b.wide,
               a.f1+b.f1, a.f2+b.f2, a.label+b.label)

# Wall primary data for the eigenvalues +1 and -1.
def scalar_primary(n, e):
    if not n:
        yield empty
        return
    for P in parts(n):
        mult = Counter(P)
        if any(s % 2 == 0 and t % 2 for s, t in mult.items()):
            continue
        z = sum(min(a, b) for a in P for b in P)
        dimC = (z - sum(s % 2 for s in P)) // 2
        odd = [s for s in mult if s % 2]
        for ds in product((1, 2), repeat=len(odd)):
            signs = dict(zip(odd, ds))
            mats, grams = [], []
            redorder, radical, wide = 1, dimC, False
            for s, t in mult.items():
                # Cayley transform of the single nilpotent Jordan block.
                U = I(s) + 2*np.triu(np.ones((s, s), dtype=int), 1)
                Hs = np.diag([(-1)**i for i in range(s)])[:, ::-1]
                if s % 2:
                    K = I(t)
                    K[-1, -1] = signs[s]
                    redorder *= orth(t, signs[s])
                    radical -= t*(t-1)//2
                    wide |= t >= 2 or signs[s] == 2  # det(Hs)=1
                else:
                    L = I(t//2)
                    Z = 0*L
                    K = np.block([[Z, L], [-L, Z]])
                    redorder *= sp(t)
                    radical -= t*(t+1)//2
                mats.append(e*np.kron(U, I(t)) % 3)
                grams.append(np.kron(Hs, K) % 3)
            A, H = block_diag(*mats), block_diag(*grams)
            assert np.array_equal(A.T @ H @ A % 3, H)
            d = det(H)
            assert d and radical >= 0
            yield Row(n, d, d if e == -1 else 1,
                      redorder*3**radical, wide, *fixed(A, H, e),
                      ((e, P, ds),))

def companion(p, s):
    f = np.array([1], dtype=int)
    for _ in range(s):
        f = np.convolve(f, p) % 3
    n = len(f)-1
    A = np.diag(np.ones(n-1, dtype=int), -1)
    A[:, -1] = -f[:-1] % 3
    return A

def invariant_gram(A):
    n = len(A)
    B = []
    for i in range(n):
        for j in range(i+1):
            H = np.zeros((n, n), dtype=int)
            H[i, j] = H[j, i] = 1
            B.append(H)
    B = np.array(B)
    E = kernel((A.T @ B @ A - B).reshape(len(B), -1).T)
    forms = (E @ B.reshape(len(B), -1)).reshape(-1, n, n) % 3
    for H in forms:
        if det(H):
            return H
    for coeff in grid(len(forms)):
        H = np.tensordot(coeff, forms, axes=1) % 3
        if det(H):
            return H
    raise ArithmeticError("no nondegenerate invariant form")

def reciprocal(p):
    return tuple(v*p[0] % 3 for v in reversed(p))

def irreducible(p):
    return Poly.from_list(list(reversed(p)), x, modulus=3).is_irreducible

def polynomials():
    for j in range(1, 5):
        for middle in product(range(3), repeat=j-1):
            p = (1,) + middle + (0,) + middle[::-1] + (1,)
            for a in range(3):
                f = p[:j] + (a,) + p[j+1:]
                if irreducible(f):
                    yield f, j, True
            for c in (1, 2):
                f = (c,) + middle + (1,)
                if f < reciprocal(f) and irreducible(f):
                    yield f, j, False

# Each other primary has dimension 2*j*|P|; the reductive factors
# of its centralizer are unitary (self-reciprocal) or general linear.
def other_primary(p, j, unitary):
    r = 3**j
    block = {}
    for s in range(1, 8//(2*j)+1):
        A = companion(p, s)
        if unitary:
            H = invariant_gram(A)
        else:
            k = len(A)
            Z = 0*I(k)
            H = np.block([[Z, I(k)], [I(k), Z]])
            inv = echelon(np.hstack([A, I(k)]))[0][:, k:]
            A = block_diag(A, inv.T)
        assert np.array_equal(A.T @ H @ A % 3, H)
        d, spin = det(H), det(2*(I(len(A))+A))
        assert d and spin and det(A) == 1
        block[s] = d, spin
    for k in range(1, 8//(2*j)+1):
        for P in parts(k):
            mult = Counter(P)
            z = sum(min(a,b) for a in P for b in P)
            c = r**(z - sum(t*t for t in mult.values()))
            b = -1 if unitary else 1
            for t in mult.values():
                c *= r**(t*(t-1)//2)*prod(r**i-b**i for i in range(1,t+1))
            yield Row(2*j*k, prod(block[s][0] for s in P) % 3,
                      prod(block[s][1] for s in P) % 3, c,
                      any(s % 2 for s in P), 0, 0, ((p, P),))

rest = [empty]
for p, j, unitary in polynomials():
    opts = list(other_primary(p, j, unitary))
    rest += [join(a, b) for a in rest for b in opts if a.n+b.n <= 8]

plus = [a for n in range(1, 10, 2) for a in scalar_primary(n, 1)]
minus = [a for n in range(0, 9, 2) for a in scalar_primary(n, -1)]
for m in (2, 3, 4):
    n = 2*m+1
    O = orth(n, 1)
    G = O//4
    rows = []
    for u in plus:
        for v in minus:
            for w in rest:
                if u.n+v.n+w.n != n:
                    continue
                a = join(join(u, v), w)
                # det(g)=1 by parity; retain Q isometric to sum x_i^2,
                # and only elements of trivial spinor norm.
                if (a.disc, a.spin) != (1, 1):
                    continue
                # -I centralizes g, has determinant -1 and square spin.
                # If the O-class splits, conjugation by a norm-2
                # reflection supplies the second Omega representative.
                h = 1 if a.wide else 2
                assert O % (a.central*h) == 0
                size = O//(a.central*h)
                assert G % size == 0
                rows.append((a, h, size))
    assert sum(h*s for a,h,s in rows) == G
    print("m =", m, "|Omega| =", G, "#Omega classes =", sum(h for a,h,s in rows))
    for norm in (1, 2):
        def f(a):
            return a.f1 if norm == 1 else a.f2
        assert sum(h*s*f(a) for a,h,s in rows) == G
        degree = max(f(a) for a,h,s in rows)
        miss = [(a,h,s) for a,h,s in rows if f(a) == 0]
        D = sum(h*s for a,h,s in miss)
        margin = 325*D-89*G
        print("norm", norm, "degree", degree, "missing classes", sum(h for a,h,s in miss),
              "D", D, "delta", Fraction(D,G), "margin", margin)
        if margin < 0:
            print("missing (primary labels, multiplicity, Omega class size):",
                  [(a.label,h,s) for a,h,s in miss])
```
