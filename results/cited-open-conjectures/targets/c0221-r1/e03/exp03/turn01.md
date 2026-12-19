```python
from collections import defaultdict
from itertools import combinations, combinations_with_replacement
from math import lcm
import sympy as s
from sympy.polys.matrices import DomainMatrix

def pivots(A):
    return list(DomainMatrix.from_Matrix(A).rref()[1])

def integer_kernel(A):
    cols = [v * lcm(*(int(x.q) for x in v)) for v in A.nullspace()]
    return s.Matrix.hstack(*cols) if cols else s.zeros(A.cols, 0)

def matrices(a):
    unmarked = defaultdict(list)
    for U in combinations(range(a + 1), 4):
        unmarked[sum(U)].append(U)
    basis = [(M, U) for M in combinations_with_replacement(range(a + 1), 3)
             for U in unmarked[a - sum(M)]]
    n = len(basis)
    rows = defaultdict(lambda: ([0] * n, [0] * n))

    def add(key, col, sign, const, slope):
        rows[key][0][col] += sign * const
        rows[key][1][col] += sign * slope

    # Basis: unnormalized column antisymmetrizer of the divided-power
    # monomial with marks on columns 0,1,2, in that exterior order.
    for col, (M, U) in enumerate(basis):
        for j, p in enumerate(M):
            rem = M[:j] + M[j+1:]
            for k in range(1, p + 1):
                b = p - k
                add(('pure', k, tuple(sorted(rem + (b,))), U),
                    col, 1, 1, b + 1)
            for k in range(-1, p + 1):
                b = p - k
                if b in U:
                    continue
                # Contraction sign (-1)^j times moving the removed
                # column past 2-j marks is +1; then sort the unmarked.
                sign = (-1)**sum(u < b for u in U)
                out = tuple(sorted(U + (b,)))
                if k == -1:  # delta: multiply by x in divided powers
                    add(('delta', 0, rem, out), col, sign, b, 0)
                else:
                    add(('mixed', k, rem, out), col, sign, 1, b)
        for j, p in enumerate(U):
            rem = U[:j] + U[j+1:]
            for k in range(1, p + 1):
                b = p - k
                if b not in rem:
                    sign = (-1)**sum(u > b for u in U[:j])
                    add(('pure', k, M, tuple(sorted(rem + (b,)))),
                        col, sign, 1, b)

    keys = sorted(k for k, (v, w) in rows.items() if any(v) or any(w))
    D = s.Matrix([rows[k][0] for k in keys if k[0] == 'delta'])
    Z = integer_kernel(D)
    keys = [k for k in keys if k[0] != 'delta']
    A, E = (s.Matrix([rows[k][i] for k in keys]) * Z for i in (0, 1))
    return basis, keys, Z, A, E

def test(a):
    basis, keys, Z, A, E = matrices(a)
    n = A.cols
    J = pivots(A)
    R = pivots(A[:, J].T)
    r = len(J)
    B = A.extract(R, J)
    V = integer_kernel(A)
    assert V.cols == n - r and A * V == s.zeros(A.rows, V.cols)
    print(f'a={a}: orbits={len(basis)}, rank(delta)={len(basis)-n}, '
          f'restricted shape={A.shape}, classical rank={r}, nullity={n-r}, '
          f'pivot det={B.det(method="domain-ge")}, rank(A1*K0)={len(pivots(E*V))}',
          flush=True)

    # Construct formal lifts, not lifts at sampled parameter values.
    T = B.inv() * E[R, :]
    d = lcm(*(int(x.q) for x in T))
    S = s.zeros(n)
    for i, j in enumerate(J):
        S[j, :] = d * T[i, :]
    H = d * E - A * S
    Y = V
    for j in range(n):
        if any(H * Y):
            print('first nonzero H*S^j*V at j =', j, flush=True)
            break
        Y = S * Y
    else:
        # Cayley-Hamilton now gives H*(I+q*S/d)^(-1)*V=0.
        # Thus (I+q*S/d)^(-1)*V is a full set of independent lifts.
        print(f'  d={d}; H*S^j*V=0 for 0 <= j < {n}; '
              f'exact formal rank={r}, formal nullity={n-r}', flush=True)
        return

    # If lifting failed, compute the exact generic rank and exhibit a
    # specific polynomial minor. An h-minor has degree at most h.
    best, witness, t = r, None, 0
    while best < n and t <= best + 1:
        M = A + t * E
        P = pivots(M)
        best = max(best, len(P))
        if len(P) > r and witness is None:
            C = P[:r+1]
            L = pivots(M[:, C].T)
            witness = (t, L, C)
        t += 1
    assert witness is not None
    t0, L, C = witness
    P, Q = A.extract(L, C), E.extract(L, C)
    values = [(P + i * Q).det(method='domain-ge') for i in range(r + 2)]
    coeffs = []
    while values:
        coeffs.append(values[0])
        values = [y - x for x, y in zip(values, values[1:])]
    print(f'  exact formal rank={best}, formal nullity={n-best}')
    print('  minor row labels:', [keys[i] for i in L])
    print('  minor column indices in Z (zero-based):', C)
    print('  det(q) coefficients in binomial(q,j) basis:', coeffs)
    print(f'  det({t0}) =', (P + t0 * Q).det(method='domain-ge'), flush=True)

for a in (10, 11, 12):
    test(a)
```
