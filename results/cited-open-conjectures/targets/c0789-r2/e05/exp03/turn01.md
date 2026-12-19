```python
from itertools import product
from collections import Counter
import numpy as np

# a + b*t is encoded as a + 5*b, with t^2 = 2.
F = np.arange(25)
X = np.arange(26)
INF, STAR = 25, 26
def enc(a, b):
    return a % 5 + 5 * (b % 5)

a, b = F[:, None] % 5, F[:, None] // 5
c, d = F[None, :] % 5, F[None, :] // 5
add = enc(a+c, b+d)
sub = enc(a-c, b-d)
mul = enc(a*c+2*b*d, a*d+b*c)
assert np.all((mul[1:] == 1).sum(axis=1) == 1)
inv = np.argmax(mul == 1, axis=1)

matrices = []
gl_count = 0
for M in product(range(5), repeat=4):
    a, b, c, d = M
    if (a*d-b*c) % 5 == 0:
        continue
    gl_count += 1
    if ((1-a)*(1-d)-b*c) % 5:
        matrices.append(M)
assert (gl_count, len(matrices)) == (480, 365)

def latin(M):
    a, b, c, d = M
    T = enc(a*(F % 5)+b*(F//5), c*(F % 5)+d*(F//5))
    L = add[F[:, None], T[sub.T]]  # x + T(y-x)
    assert np.array_equal(np.diag(L), F)
    assert np.all(np.sort(L, axis=1) == F)
    assert np.all(np.sort(L, axis=0) == F[:, None])
    return L

tables = {M: latin(M) for M in matrices}
R, C = np.where(~np.eye(26, dtype=bool))

def chart(i, swap):
    domain = X[X != i]
    if i == INF:
        vals = domain.copy()
    else:
        vals = np.zeros(25, dtype=int)
        finite = domain != INF
        vals[finite] = inv[sub[domain[finite], i]]
        if swap:
            vals = np.where(vals == 0, 1, np.where(vals == 1, 0, vals))
    assert np.array_equal(np.sort(vals), F)
    forward = np.full(26, -1)
    forward[domain] = vals
    interior = (R != i) & (C != i)
    return (np.where(C == i, STAR, C), interior, domain[np.argsort(vals)],
            forward[R[interior]], forward[C[interior]])

def square(ch, L):
    base, interior, back, x, y = ch
    out = base.copy()
    out[interior] = back[L[x, y]]
    return out

p, q = np.indices((27, 27))
def target(j):
    return ((p != 0) & (q != j) & (p != q) & ~((p == j) & (q == 0))).ravel()
want = {j: target(j) for j in range(1, 26)}
assert all(w.sum() == len(R) == 650 for w in want.values())

def histogram(A, B):
    return np.bincount(27*A+B, minlength=729)

def certify(squares):
    # Rows: P_i, P_i^*, then P_(x,y) in the order of (R,C).
    # Columns: the two base lines, then all ordered distinct (i,j).
    i, j = np.where(~np.eye(27, dtype=bool))
    line = np.full((27, 27), -1)
    line[i, j] = np.arange(2, 704)
    A = np.zeros((704, 704), dtype=np.int32)
    A[:27, 0] = A[27:54, 1] = 1
    A[i, line[i, j]] = A[27+j, line[i, j]] = 1
    for k, values in enumerate([*squares, R]):  # f_STAR(x,y) = x
        assert np.all(values != k)
        A[54+np.arange(650), line[k, values]] = 1
    assert np.all(A.sum(axis=0) == 27) and np.all(A.sum(axis=1) == 27)
    I = np.eye(704, dtype=np.int32)
    P = 26*I + 1 - A @ A.T
    assert np.all((P == 0) | (P == 1)) and not np.diag(P).any()
    assert np.array_equal(P, P.T) and np.all(P.sum(axis=1) == 1)
    print("704x704 certificate: all degrees 27; AA^T=26I+J-P;",
          "antipodal pairs =", int(P.sum())//2)

for swap in (False, True):
    charts = [chart(i, swap) for i in X]
    pass_by_shift = np.zeros(24, dtype=int)
    pass_by_seed = Counter()
    unit_missing = []
    unit_no_forbidden = 0
    survivors = []
    best = None
    for M, L in tables.items():
        A0 = square(charts[0], L)
        passes = 0
        for j in range(1, 25):
            Aj = square(charts[j], L)
            h = histogram(A0, Aj)
            ok = np.array_equal(h, want[j])
            pass_by_shift[j-1] += ok
            passes += int(ok)
            if j == 1:
                missing = int(np.count_nonzero(want[j] & (h == 0)))
                unit_missing.append(missing)
                unit_no_forbidden += int(not h[~want[j]].any())
                if best is None or missing < best[0]:
                    best = (missing, M, h, A0, Aj)
        pass_by_seed[passes] += 1
        if passes == 24:
            survivors.append(M)

    print("tau =", "(0 1)" if swap else "id", "; tested", len(tables)*24, "histograms")
    print("passing seeds by shift 1..24:", pass_by_shift.tolist())
    print("number of passing shifts -> seeds:", dict(sorted(pass_by_seed.items())))
    print("shift 1: min/max missing required pairs =", min(unit_missing), max(unit_missing),
          "; seeds with no forbidden occurrence =", unit_no_forbidden)
    missing, M, h, A0, A1 = best
    print("best shift-1 seed (row-major T):", M,
          "; multiplicity -> number of required pairs:",
          dict(sorted(Counter(map(int, h[want[1]])).items())))
    excess = np.flatnonzero(h > want[1])
    if len(excess):
        key = int(excess[0])
        loc = np.flatnonzero(27*A0+A1 == key)
        print("witness pair", divmod(key, 27), "expected", int(want[1][key]),
              "observed", len(loc), "at", list(zip(R[loc].tolist(), C[loc].tolist())))

    print("finite survivors:", survivors)
    for M in survivors:
        finite = [square(charts[i], tables[M]) for i in range(25)]
        for U, L in tables.items():
            B = square(charts[INF], L)
            if np.array_equal(histogram(finite[0], B), want[INF]):
                certify([*finite, B])
                print("COUNTEREXAMPLE: swap =", swap, "T =", M, "U =", U)
                raise SystemExit
print("No compatible full family.")
```
