```python
from itertools import product
from collections import defaultdict
import numpy as np
from sympy import SparseMatrix, QQ
from sympy.polys.matrices import DomainMatrix

def compositions(t, n):
    if n == 1:
        yield (t,)
    else:
        for i in range(t + 1):
            for tail in compositions(t - i, n - 1):
                yield (i,) + tail

def dm(m, n, entries):
    return DomainMatrix.from_Matrix(SparseMatrix(m, n, entries)).convert_to(QQ).to_sparse()

def block(degree):
    cols = []
    for exps in product(*(list(compositions(t, 5)) for t in degree)):
        a = tuple(zip(*exps))
        if all(a[i] < a[i+1] for i in range(4)):
            cols.append(a)
    cols.sort()
    terms = defaultdict(list)
    for c, a in enumerate(cols):
        for j, u in enumerate(a):
            for d in product(*(range(x+1) for x in u)):
                if not any(d):
                    continue
                b = tuple(x-y for x, y in zip(u, d))
                seq = a[:j] + (b,) + a[j+1:]
                if len(set(seq)) < 5:
                    continue
                inv = sum(seq[i] > seq[k] for i in range(5) for k in range(i+1, 5))
                terms[d, tuple(sorted(seq))].append((c, (-1)**inv, sum(b)))
    e0, e1 = defaultdict(int), defaultdict(int)
    for i, key in enumerate(sorted(terms)):
        for c, s, w in terms[key]:
            e0[i, c] += s
            e1[i, c] += s*w
    return tuple(dm(len(terms), len(cols), e) for e in (e0, e1))

def part(M, rows, cols):
    return M.extract(list(rows), list(cols)).to_sparse()

def rowbasis(M):
    R, piv = M.rref()
    return part(R, range(len(piv)), range(M.shape[1]))

def jump_minor(A0, A1, r):
    a, b = (np.array(A.to_Matrix().tolist(), dtype=np.int64) for A in (A0, A1))
    for p in (65537, 1000003, 1000033):
        for q in range(1, r+3):
            M = (a + q*b) % p
            ids, cols, det = list(range(M.shape[0])), [], 1
            for j in range(M.shape[1]):
                h = len(cols)
                nz = np.flatnonzero(M[h:, j])
                if not len(nz):
                    continue
                i = h + int(nz[0])
                M[[h, i]] = M[[i, h]]
                ids[h], ids[i] = ids[i], ids[h]
                v = int(M[h, j])
                det = det*v % p
                cols.append(j)
                if len(cols) == r+1:
                    print("jump minor: q, prime, det =", q, p, det,
                          "\nordered 0-based rows =", ids[:r+1],
                          "\nordered 0-based columns =", cols, flush=True)
                    return
                factors = M[h+1:, j] * pow(v, -1, p) % p
                M[h+1:] = (M[h+1:] - factors[:, None]*M[h]) % p
    print("No modular witness at the attempted nodes.", flush=True)

def test(degree):
    A0, A1 = block(degree)
    m, n = A0.shape
    print("degree, matrix shape:", degree, (m, n), flush=True)
    # Row operations on the pair give [U H; 0 B; 0 0].
    R, piv = A0.hstack(A1).rref()
    P = [j for j in piv if j < n]
    r = len(P)
    U = part(R, range(r), range(n))
    H = part(R, range(r), range(n, 2*n))
    B = part(R, range(r, len(piv)), range(n, 2*n))
    E = dm(n, r, {(j, i): 1 for i, j in enumerate(P)})
    S = -(E*H)  # canonical correction on ker B, with free coordinates zero
    K = U.nullspace().transpose().to_sparse()
    assert K.shape == (n, 5) and (A0*K).is_zero_matrix
    Y = S*K
    first = (B*K).rank()
    print("classical rank, nullity, rank(A1 K), first obstruction rank:",
          r, K.shape[1], (A1*K).rank(), first, flush=True)
    if first:
        jump_minor(A0, A1, r)
        return False
    assert (A0*Y + A1*K).is_zero_matrix
    second = (B*Y).rank()
    print("second obstruction rank:", second, flush=True)
    if second:
        jump_minor(A0, A1, r)
        return False
    assert (A0*(S*Y) + A1*Y).is_zero_matrix

    W = B  # rows annihilating V_1
    dims = [n, n-W.shape[0]]
    while True:
        assert (W*K).is_zero_matrix
        # Since ker A0 is in V_k, any correction is in V_k iff S v is.
        Wnext = rowbasis(B.vstack(W*S))
        dims.append(n-Wnext.shape[0])
        if not (Wnext*K).is_zero_matrix:
            print("V dimensions:", dims, "surviving classical dimension:",
                  5-(Wnext*K).rank(), flush=True)
            jump_minor(A0, A1, r)
            return False
        if dims[-1] == dims[-2]:
            break
        W = Wnext
    V = W.nullspace().transpose().to_sparse()
    SV = S*V
    assert (W*SV).is_zero_matrix and (A0*SV + A1*V).is_zero_matrix
    print("V dimensions through stabilization:", dims,
          "\nstable V dimension, classical vectors lifted:", V.shape[1], K.shape[1],
          flush=True)
    return True

if test((3, 3, 2)):
    test((4, 2, 2))
```
