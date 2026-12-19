```python
from itertools import permutations, product, combinations
from pathlib import Path
from tempfile import mkdtemp
from time import monotonic
import numpy as np

start = monotonic()
artifact = Path(mkdtemp(prefix="macdonald_box_"))
limit = (1 << 63) - 1
delta = (3, 2, 1, 0)
perms = [(p, (-1) ** sum(p[i] < p[j] for i, j in combinations(range(4), 2)))
         for p in permutations(delta)]

def magnitude(a):
    return max(abs(int(a.min())), abs(int(a.max())))

def trim(a):
    nz = np.flatnonzero(a)
    return a[:int(nz[-1]) + 1] if nz.size else a[:1]

def mulbin(a, h):
    b = np.zeros(len(a) + h, dtype=a.dtype)
    b[:len(a)] = a
    b[h:] -= a
    return b

def divbin(a, h):
    # Exact division by 1-t^h, checking the remainder in every residue class.
    if a.dtype != object and magnitude(a) * ((len(a) + h - 1) // h) > limit:
        a = a.astype(object)
    b = np.zeros(((len(a) + h - 1) // h) * h, dtype=a.dtype)
    b[:len(a)] = a
    rows = b.reshape(-1, h)
    np.cumsum(rows, axis=0, out=rows)
    assert not np.any(rows[-1]), ("nonzero remainder", h)
    if len(a) <= h:
        assert not np.any(a)
        return a[:1]
    return b[:len(a) - h]

def factors(L, exps):
    if L in exps:
        return None
    return (sum(min(L, e) for e in exps),
            tuple(abs(e - L) for e in exps),
            (-1) ** sum(e < L for e in exps))

def box(r, k):
    lam = (3*r, 2*r, r, 0)
    grid = list(product(range(r+1), repeat=3))
    def weight(g):
        a, b, c = g
        return (3*r-a, 2*r+a-b, r+b-c, c)
    weights = [weight(g) for g in grid]
    targets = sorted({v for v in weights if all(v[i] >= v[i+1] for i in range(3))},
                     reverse=True)
    D = k * sum(v*(v-1)//2 for v in lam) + 10*r
    seed = np.array([1], dtype=np.int64)
    for i, row in enumerate(lam):
        for j in range(1, row+1):
            h = k*(row-j) + 1 + sum(v >= j for v in lam[i+1:])
            seed = mulbin(seed, h)
    assert len(seed) == D+1
    J, bounds = {lam: seed}, {lam: magnitude(seed)}
    spectrum = [k*lam[i]+delta[i] for i in range(4)]

    # Multiply the Macdonald determinant eigen-equation by the Vandermonde.
    # At eigenparameter t^L the lambda eigenvalue is zero. Extract x^(mu+delta).
    for mu in targets[1:]:
        diag = tuple(k*mu[i]+delta[i] for i in range(4))
        L = min(e for e in spectrum if e not in diag)
        s0, hs0, sign0 = factors(L, diag)
        terms = []
        for p, parity in perms[1:]:
            v = tuple(mu[i]+delta[i]-p[i] for i in range(4))
            if min(v) < 0:
                continue
            nu = tuple(sorted(v, reverse=True))
            if nu not in J:
                assert any(sum(nu[:j]) > sum(lam[:j]) for j in (1, 2, 3))
                continue
            f = factors(L, tuple(k*v[i]+p[i] for i in range(4)))
            if f:
                s, hs, sign = f
                terms.append((nu, s, hs, -parity*sign*sign0))
        assert terms
        dtype = object if 16*sum(bounds[nu] for nu, *_ in terms) > limit else np.int64
        a = np.zeros(max(s+sum(hs)+len(J[nu]) for nu, s, hs, _ in terms), dtype=dtype)
        for nu, s, hs, sign in terms:
            b = J[nu].astype(dtype, copy=False)
            for h in hs:
                b = mulbin(b, h)
            part = a[s:s+len(b)]
            if sign == 1:
                part += b
            else:
                part -= b
        assert not np.any(a[:s0])
        a = trim(a[s0:])
        for h in sorted(hs0, reverse=True):
            a = divbin(a, h)
        a = trim(a)
        assert len(a) <= D+1
        bounds[mu] = magnitude(a)
        J[mu] = a.astype(np.int64) if a.dtype == object and bounds[mu] <= limit else a

    # Equation (2.18), or equivalently the kernel in (4.1).
    dtype = object if max(bounds.values()) > limit else np.int64
    F = np.zeros((len(grid), D+3*r+1), dtype=dtype)
    for i, v in enumerate(weights):
        a = J.get(tuple(sorted(v, reverse=True)))
        if a is not None:
            F[i, :len(a)] = a
    for u, v in combinations(range(4), 2):
        if F.dtype != object and (2*r+1)*magnitude(F) > limit:
            F = F.astype(object)
        old, F = F, F.copy()
        step = sum((r+1)**(2-j) for j in range(u, v))
        for i, g in enumerate(grid):
            if min(g[u:v]) > 0:
                F[i] -= old[i-step]
                F[i, 1:] += F[i-step, :-1]
    return {v: F[i] for i, v in enumerate(weights) if v in J}

def scan(r, k, F):
    n = 6*r
    tested = positive = holes = 0
    examples = {}
    for mu, f in F.items():
        h = f.astype(object)
        for _ in range(n):
            np.cumsum(h, out=h)
            assert h[-1] == 0, ("normalization remainder", r, k, mu)
            h = h[:-1]
        bad = np.flatnonzero(h < 0)
        if bad.size:
            d = int(bad[0])
            print("CANDIDATE", (3*r, 2*r, r), mu, k, d, int(h[d]), flush=True)
            return False
        nz = np.flatnonzero(h)
        assert nz.size
        lo, hi = int(nz[0]), int(nz[-1])
        tested += len(h)
        positive += nz.size
        holes += hi-lo+1-nz.size
        if mu in ((2*r, 2*r, r, r), (2*r+1, 2*r-1, r+1, r-1)):
            examples[mu] = (lo, hi, tuple(map(int, h[lo:lo+3])),
                            tuple(map(int, h[max(lo, hi-2):hi+1])))
    print("r,k,targets,degrees,positive,interior_zeros =", r, k, len(F), tested,
          positive, holes, "corner/off-diagonal (lo,hi,first3,last3) =", examples,
          "seconds =", round(monotonic()-start, 1), flush=True)
    return True

def run():
    for r in range(2, 9):
        for k in sorted({2, 3, 4, r, r+1, 2*r+1}):
            if not scan(r, k, box(r, k)):
                return
        if r == 2:
            # deg_t J <= n+n(lambda)=10r by integrality and inversion;
            # the six kernel factors add at most sum(gaps)<=3r.
            K = 13*r+1
            F = box(r, K)
            assert all(magnitude(f) <= limit for f in F.values())
            path = artifact / "r2_separated.npz"
            np.savez_compressed(path, **{"_".join(map(str, mu)): f.astype(np.int64)
                                         for mu, f in F.items()})
            print("Separating substitution q=t^%d; exact four-part box numerators:" % K,
                  path, flush=True)
    print("Completed the prescribed four-variable scans. Targets with more than four "
          "parts, if included under the literal prefix-gap condition, are not counted.")

run()
```
