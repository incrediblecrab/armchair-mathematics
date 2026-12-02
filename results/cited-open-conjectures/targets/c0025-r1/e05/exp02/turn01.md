```python
from collections import Counter
from fractions import Fraction
from itertools import product
from math import prod
from functools import cache
import numpy as np

def eye(n):
    return np.eye(n, dtype=np.int64)

def diag(arrays):
    n = sum(len(A) for A in arrays)
    B = np.zeros((n, n), dtype=np.int64)
    k = 0
    for A in arrays:
        t = len(A)
        B[k:k+t, k:k+t] = A
        k += t
    return B

def rref(A):
    A = A.copy() % 3
    r, piv, det = 0, [], 1
    for j in range(A.shape[1]):
        ix = np.flatnonzero(A[r:, j])
        if not len(ix):
            continue
        i = r + int(ix[0])
        if i != r:
            A[[r, i]] = A[[i, r]]
            det = -det
        v = int(A[r, j])
        det = det * v % 3
        row = A[r] * v % 3
        A = (A - A[:, j:j+1] * row) % 3
        A[r] = row
        piv.append(j)
        r += 1
        if r == len(A):
            break
    return A, piv, det % 3

def determinant(A):
    _, piv, v = rref(A)
    return v if len(piv) == len(A) else 0

def inverse(A):
    n = len(A)
    R, p, _ = rref(np.column_stack((A, eye(n))))
    assert p == list(range(n))
    return R[:, n:]

def kernel(A):
    R, p, _ = rref(A)
    f = [j for j in range(len(A)) if j not in p]
    K = eye(len(A))[:, f]
    K[p, :] = -R[:len(p), f] % 3
    return K

@cache
def vectors(k):
    return np.array(list(product(range(3), repeat=k)), dtype=np.int64).reshape(3**k, k)

def lines(B):
    V = vectors(len(B))
    vals = ((V @ B) * V).sum(axis=1) % 3
    return tuple(int(np.count_nonzero(vals == a)) // 2 for a in (1, 2))

def spinor(B, g):
    # Successively fix the vectors of an orthogonal basis by reflections.
    A, E, spin = g.copy() % 3, eye(len(B)), 1
    while E.shape[1]:
        H = E.T @ B @ E % 3
        ids = np.flatnonzero(np.diag(H))
        if len(ids):
            i = int(ids[0])
            v = E[:, i]
        else:
            i, j = np.argwhere(H != 0)[0]
            v = (E[:, i] + E[:, j]) % 3
        qv = int(v @ B @ v % 3)
        E = np.delete(E, i, axis=1)
        E = (E - qv * np.outer(v, v @ B @ E)) % 3
        a = A @ v % 3
        if np.array_equal(a, v):
            continue
        w = (a - v) % 3
        ws = [w] if w @ B @ w % 3 else [(a + v) % 3, v]
        for w in ws:
            q = int(w @ B @ w % 3)
            assert q != 0
            spin = spin * q % 3
            A = (A - 2*q*np.outer(w, w @ B @ A)) % 3
        assert np.array_equal(A @ v % 3, v)
    assert np.array_equal(A, eye(len(B)))
    return spin

def partitions(n, top=None):
    if n == 0:
        yield ()
    else:
        for j in range(1, min(n, top if top is not None else n) + 1):
            for rest in partitions(n-j, j):
                yield (j,) + rest

def colsum(p):
    return sum(sum(j >= i for j in p)**2 for i in range(1, max(p, default=0)+1))

def sp(n):
    h = n//2
    return 3**(h*h) * prod(3**(2*i)-1 for i in range(1, h+1))

def orth(n, disc):
    h = n//2
    if n % 2:
        return 2*sp(2*h)
    if n == 0:
        return 1
    eps = 1 if disc == (-1)**h % 3 else -1
    return 2*3**(h*(h-1))*(3**h-eps)*prod(3**(2*i)-1 for i in range(1,h))

def join(parts):
    return (diag([g for g,B,c in parts]), diag([B for g,B,c in parts]),
            prod(c for g,B,c in parts))

# The +/-1-primary representatives use the Cayley transform of a
# skew-adjoint nilpotent. Odd block lengths have orthogonal multiplicity
# spaces, even lengths symplectic ones.
def unipotents(n):
    for p in partitions(n):
        m = Counter(p)
        if any(j % 2 == 0 and k % 2 for j,k in m.items()):
            continue
        odd = [j for j in m if j % 2]
        dimC = (colsum(p) - sum(m[j] for j in odd))//2
        dimL = sum(k*(k-1 if j % 2 else k+1)//2 for j,k in m.items())
        for discs in product((1,2), repeat=len(odd)):
            ds = dict(zip(odd, discs))
            C, gs, Bs = 3**(dimC-dimL), [], []
            for j,k in m.items():
                I = eye(j)
                N = np.diag(np.ones(j-1, dtype=np.int64), 1)
                U = (I+N) @ inverse(I-N) % 3
                T = np.diag([(-1)**i for i in range(j)])[:, ::-1]
                if j % 2:
                    M = eye(k)
                    M[-1,-1] = ds[j]
                    C *= orth(k, ds[j])
                else:
                    I0 = eye(k//2)
                    Z = 0*I0
                    M = np.block([[Z,I0],[-I0,Z]])
                    C *= sp(k)
                gs.append(np.kron(eye(k), U))
                Bs.append(np.kron(M, T))
            yield diag(gs), diag(Bs) % 3, C

# Monic irreducibles and reciprocal pairs, coefficients low degree first.
small = []
def irreducible(f):
    for h in small:
        if 2*(len(h)-1) > len(f)-1:
            break
        r = list(f)
        while len(r) >= len(h):
            t, a = len(r)-len(h), r[-1]
            for i,b in enumerate(h):
                r[t+i] = (r[t+i] - a*b) % 3
            while r and not r[-1]:
                r.pop()
        if not r:
            return False
    return True

for k in range(1,5):
    for a in product(range(3), repeat=k):
        f = a+(1,)
        if a[0] and irreducible(f):
            small.append(f)

factors = []
for f in small:
    rev = tuple(a*f[0] % 3 for a in reversed(f))
    if f < rev:
        factors.append((f, False))
for k in range(1,5):
    for a in product(range(3), repeat=k):
        f = (1,)+a+tuple(reversed(a[:-1]))+(1,)
        if irreducible(f):
            factors.append((f, True))

@cache
def primary_block(f, unitary, j):
    h = [1]
    for _ in range(j):
        h = np.convolve(h, f) % 3
    n = len(h)-1
    A = np.roll(eye(n), 1, axis=0)
    A[:, -1] = -np.array(h[:-1]) % 3
    inv = inverse(A)
    if not unitary:
        I, Z = eye(n), 0*eye(n)
        return diag([A, inv.T]), np.block([[Z,I],[I,Z]])
    # In R=F3[t]/(f^j), use B(x,y)=L(x* y) where *=t -> t^-1.
    # Symmetrize coefficient functionals to make L invariant under *.
    I = eye(n)
    v = I[:,0]
    cols = []
    for i in range(n):
        cols.append((I[:,i]+v) % 3)
        v = inv @ v % 3
    ix = np.abs(np.arange(n)[:,None]-np.arange(n))
    for row in np.array(cols).T:
        B = row[ix]
        if determinant(B):
            assert not np.any((A.T @ B @ A-B) % 3)
            return A, B
    raise AssertionError(("no invariant form", f, j))

others = {0: [join([])]}
for f, unitary in factors:
    k = (len(f)-1)//2 if unitary else len(f)-1
    u = 3**k
    options = []
    for n in range(1, 8//(2*k)+1):
        for p in partitions(n):
            mult = Counter(p)
            C = u**(colsum(p)-sum(m*m for m in mult.values()))
            for m in mult.values():
                C *= u**(m*(m-1)//2) * prod(
                    u**i - ((-1)**i if unitary else 1) for i in range(1,m+1))
            blocks = [primary_block(f,unitary,j) for j in p]
            options.append((diag([a for a,b in blocks]), diag([b for a,b in blocks]), C))
    new = {n: list(reps) for n,reps in others.items()}
    for n,reps in others.items():
        for z in options:
            t = n+len(z[0])
            if t <= 8:
                new.setdefault(t, []).extend(join([w,z]) for w in reps)
    others = new

U = [list(unipotents(n)) for n in range(10)]
for d in (7,9):
    O = orth(d,1)
    G = O//4
    bins = [0]*4
    moments = [0,0]
    SOmass = classes = retained = 0
    for t,reps in others.items():
        for minus in range(0,d-t+1,2):
            plus = d-t-minus
            for P,M,R in product(U[plus], U[minus], reps):
                g,B,C = join([P, (-M[0],M[1],M[2]), R])
                if determinant(B) != 1:
                    continue
                assert determinant(g) == 1 and not np.any((g.T @ B @ g - B) % 3)
                assert O % C == 0
                w = O//C  # O = SO x <-I> in odd dimension, so this is the SO-class size.
                SOmass += w
                classes += 1
                if spinor(B,g) != 1:
                    continue
                retained += 1
                hits = [0,0]
                for e in (1,-1):
                    K = kernel(g-e*eye(d))
                    a,b = lines(K.T @ B @ K % 3)
                    hits[0] += a
                    hits[1] += b
                bins[int(hits[0]>0)+2*int(hits[1]>0)] += w
                for i in range(2):
                    moments[i] += w*hits[i]
    assert SOmass == 2*G and sum(bins) == G and moments == [G,G]
    print("dimension, |Omega|, SO classes, retained:", d, G, classes, retained)
    print("neither, only +1, only -1, both:", *bins)
    for i,degree in enumerate(lines(eye(d))):
        D = bins[0]+bins[2-i]
        print("norm, degree, D, delta, 325D-89|Omega|:",
              (1,-1)[i], degree, D, Fraction(D,G), 325*D-89*G)
```
