```python
from itertools import product
from math import comb, prod
import numpy as np
import sympy as sp

# Coordinate order: e1,...,e6,b1,...,b6.
caps = (1,)*6 + (3, 4) + (1,)*4
shape = tuple(c+1 for c in caps)
N = prod(shape)
cols = [1 << i for i in range(6)] + [63 ^ (1 << i) for i in range(6)]
assert N == 20480 and sum(caps) == 17

def binary_rank(s):
    basis = [0]*6
    for i, v in enumerate(cols):
        if s >> i & 1:
            while v:
                j = v.bit_length()-1
                if not basis[j]:
                    basis[j] = v
                    break
                v ^= basis[j]
    return sum(bool(v) for v in basis)

base = [binary_rank(s) for s in range(4096)]
occupancies = []
for y in product(*(range(n) for n in shape)):
    s = sum(1 << i for i, a in enumerate(y) if a)
    singles = tuple(1 << i for i, a in enumerate(y) if a == 1)
    mult = comb(3, y[6])*comb(4, y[7])
    occupancies.append((s, singles, sum(y), mult))

def binomial_zeta(A):
    # At y, sum A[w] * product_i binom(y_i,w_i) over w <= y.
    T = A.reshape(shape + (A.shape[1],))
    for i, c in enumerate(caps):
        V = np.moveaxis(T, i, 0)
        for t in range(c, 0, -1):
            for u in range(t):
                V[t] += comb(t, u)*V[u]
    return A

z = sp.symbols("z")

def experiment(equal):
    d = base.copy()
    relaxed = []
    for t in range(64):
        if t.bit_count() % 2 and ((t & 3) in (0, 3)) == equal:
            s = (63 ^ t) | (t << 6)
            assert base[s] == 5
            assert all(base[s ^ (1 << i)] == (5 if s >> i & 1 else 6)
                       for i in range(12))
            d[s] += 1
            relaxed.append(t)
    assert len(relaxed) == 16
    assert all(sum((t >> i) & 1 for t in relaxed) == 8 for i in (0, 1))

    groups = [[] for _ in range(12)]
    flat_count = 0
    for index, (s, singles, size, mult) in enumerate(occupancies):
        if all(d[s ^ bit] == d[s] for bit in singles):
            groups[size-d[s]].append(index)  # dual corank = |y| - d(y)
            flat_count += mult
    assert groups[0] == [0] and groups[11] == [N-1]
    groups = [np.array(I, dtype=int) for I in groups]

    # H[y] is the interval from the flat E\y to the top.
    # Solve Q H = R, Q_j=(-1)^j*(1+...+x^j), R_j=(-x)^j.
    H = np.zeros((N, 12), dtype=object)
    for k, I in enumerate(groups):
        H[I, k] += (-1)**k
        width = max(k, 1)
        assert not H[I, width:].any()
        assert np.array_equal(H[I, :width], H[I, :width][:, ::-1])
        if k == 11:
            break
        A = np.zeros((N, width), dtype=object)
        A[I] = H[I, :width]
        binomial_zeta(A)
        for j in range(k+1, 12):
            J = groups[j]
            contribution = (-1)**(j-k+1)*A[J]
            for t in range(j-k+1):
                H[J, t:t+width] += contribution

    h = list(map(int, H[-1, :11]))
    rem = h.copy()
    gamma = []
    for i in range(6):
        g = rem[i]
        gamma.append(g)
        for j in range(11-2*i):
            rem[i+j] -= g*comb(10-2*i, j)
    assert not any(rem)
    # Independent constant check: T_{N*}(1,0)=T_N(0,1).
    mu_abs = sum((-1)**(6-size)*mult for s, _, size, mult in occupancies
                 if size == d[s])
    assert gamma[0] == mu_abs

    P = sp.Poly.from_list(gamma[::-1], z, domain=sp.QQ)
    chain = P.sturm()
    def variations(x):
        if x == -sp.oo:
            vals = [p.LC()*(-1)**p.degree() for p in chain]
        elif x == sp.oo:
            vals = [p.LC() for p in chain]
        else:
            vals = [p.eval(x) for p in chain]
        signs = [sp.sign(v) for v in vals if v]
        return sum(a != b for a, b in zip(signs, signs[1:]))

    print("equal" if equal else "unequal",
          "flat orbits:", sum(map(len, groups)), "labeled flats:", flat_count)
    print("H ascending:", h)
    print("gamma ascending:", gamma)
    print("degree, gcd degree:", P.degree(), P.gcd(P.diff()).degree(),
          "Sturm V(-inf),V(0),V(+inf):", [variations(x) for x in (-sp.oo, 0, sp.oo)])
    return gamma, P, variations

a, P, V = experiment(True)
b, U, W = experiment(False)
print("equal minus unequal:", [i-j for i, j in zip(a, b)])
assert a[0]-b[0] == 48

# Find simple rational cuts that separate roots of both quintics at once.
cuts = {}
for height in range(2, 257):
    for num in range(1, min(height, 12)):
        den = height-num
        x = sp.Rational(-num, den)
        if x.q != den or not P.eval(x) or not U.eval(x):
            continue
        k = V(x)-V(0)
        if 1 <= k <= 4 and k not in cuts and W(x)-W(0) == k:
            cuts[k] = x
    if len(cuts) == 4:
        break
print("common cuts indexed by number of roots between cut and zero:", sorted(cuts.items()))
```
