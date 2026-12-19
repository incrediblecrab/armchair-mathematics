```python
from fractions import Fraction
from itertools import product
from time import monotonic
import numpy as np
from sympy import Matrix, Rational

def icbrt(n):
    lo, hi = 0, 1 << ((n.bit_length() + 2) // 3)
    while hi - lo > 1:
        m = (lo + hi) // 2
        if m**3 <= n:
            lo = m
        else:
            hi = m
    return lo

def certificate(N, a, b, p, q):
    B = Matrix([[N, -a, -b], [0, 1, 0], [0, 0, 1]])
    odd = [j for j in range(3) if sum(B[:, j]) % 2]
    j = odd[0]
    for k in odd[1:]:
        B[:, k] -= B[:, j]
    B[:, j] *= 2
    assert B.det() == 2*N
    C = B.adjugate().T
    assert B.T*C == 2*N*Matrix.eye(3)
    labels = np.array([z for z in product(range(-4, 5), range(-3, 4), range(-3, 4))
                       if z != (0, 0, 0)], dtype=np.int64)
    print("certificate (N,a,b) =", (N,a,b), "B =", B.tolist())
    for name, T, expected in [("primal", B, p), ("scaled dual", C, 2*q)]:
        Rt, Ut = T.T.lll_transform(delta=Rational(3, 4))
        R, U = Rt.T, Ut.T
        assert T*U == R and abs(U.det()) == 1
        vectors = labels @ np.array(R.tolist(), dtype=np.int64).T
        lengths = np.abs(vectors).sum(axis=1)
        i = int(lengths.argmin())
        assert int(lengths[i]) == expected
        print(name, "U =", U.tolist(), "R =", R.tolist(), "label =", labels[i].tolist(),
              "vector =", vectors[i].tolist(), "F =", expected)
    print("product =", Fraction(p*q, N), flush=True)

def scan(N, cutoff):
    h = N//2
    # The paper's packing bound applies separately to B and B^{-T}.
    # All primal lengths are even; q denotes N times the dual systole.
    D = 2*(icbrt(216*N//19)//2)
    Q = min(h, icbrt(54*N*N//19))
    lower = (cutoff.numerator*N + cutoff.denominator*D-1)//(cutoff.denominator*D)
    if lower > Q:
        return [], None

    # Independent coordinate reflections and interchange of y,z preserve both systoles.
    a, b = np.triu_indices(h+1)
    ok = ((a & b & 1) == 0)
    a, b = a[ok].astype(np.int32), b[ok].astype(np.int32)
    s = np.arange(h+1, dtype=np.int32)
    dist = np.abs((s[:, None]*s[None, :] + h) % N - h)
    q = np.full(a.size, Q, dtype=np.int32)
    # Dual cosets modulo Z^3: t(1,a,b)/N + e(1,1,1)/2.
    # Their centered numerator lengths are w and 3h-w; t and -t agree.
    for t in range(1, h+1):
        if min(t, h-t) >= Q:
            continue
        w = t + dist[t, a] + dist[t, b]
        np.minimum(q, np.minimum(w, 3*h-w), out=q)
        if lower and t % 6 == 0:
            ok = q >= lower
            a, b, q = a[ok], b[ok], q[ok]
            if not a.size:
                return [], None
    ok = q >= lower
    a, b, q = a[ok], b[ok], q[ok]
    if not a.size:
        return [], None

    p = np.empty_like(q)
    for pa, pb in [(0,0), (0,1), (1,0)]:
        ix = np.flatnonzero(((a & 1) == pa) & ((b & 1) == pb))
        if not ix.size:
            continue
        # For given y,z, the least possible |x| is |ay+bz| centered mod N.
        # Parity is independent of the lift since N is even. The omitted
        # y=z=0 direction has least nonzero length N>D.
        yz = [(y,z) for y in range(D+1) for z in range(-D+y, D-y+1)
              if (y or z > 0) and ((1-pa)*y + (1-pb)*z) % 2 == 0]
        y,z = np.array(yz, dtype=np.int32).T
        cost = y + np.abs(z)
        for k in range(0, ix.size, 512):
            j = ix[k:k+512]
            x = np.abs((a[j,None]*y + b[j,None]*z + h) % N - h)
            p[j] = (cost + x).min(axis=1)
    assert np.all((p <= D) & (p % 2 == 0))
    score = p*q
    def witness(i):
        return (N, int(a[i]), int(b[i]), int(p[i]), int(q[i]))
    if score.max() > 3*N:
        return [], witness(int(score.argmax()))
    rows = []
    for value in np.unique(score)[-2:]:
        ix = np.flatnonzero(score == value)
        rows.append((Fraction(int(value), N), witness(ix[0]), len(ix)))
    return rows, None

start = monotonic()
overall = (Fraction(0), None)
end = 24
for last in (64, 128, 256, 512, 768, 1024, 1536):
    first = end + 2
    leaders = {}
    represented = 0
    for N in range(first, last+1, 2):
        cutoff = min(leaders) if len(leaders) == 2 else Fraction(0)
        rows, hit = scan(N, cutoff)
        if hit:
            print("STRICT COUNTEREXAMPLE")
            certificate(*hit)
            raise SystemExit
        for r, w, count in rows:
            if r in leaders:
                leaders[r][1] += count
            else:
                leaders[r] = [w, count]
        while len(leaders) > 2:
            del leaders[min(leaders)]
        if leaders and max(leaders) > overall[0]:
            overall = (max(leaders), leaders[max(leaders)][0])
        h = N//2
        odds = (h+1)//2
        represented += (h+1)*(h+2)//2 - odds*(odds+1)//2
        end = N
        if monotonic()-start > 235:
            break
    print("even N", first, "through", end, "parameter representatives", represented,
          "top distinct products (ratio; N,a,b,p,q; multiplicity)",
          [(str(r), *leaders[r]) for r in sorted(leaders, reverse=True)], flush=True)
    if monotonic()-start > 235:
        break
print("no strict hit through", end, "overall best:")
certificate(*overall[1])
```
