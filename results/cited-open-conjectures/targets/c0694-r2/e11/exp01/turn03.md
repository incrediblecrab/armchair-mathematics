```python
from pathlib import Path
import tempfile

matches = list(Path(".").glob("s16_tree_lift_*/A.npz"))
assert len(matches) == 1
work = matches[0].parent.resolve()
src = r'''
from pathlib import Path
from math import gcd, factorial, prod
import time
import numpy as np
from scipy import sparse
from sympy import prevprime

work = Path(__file__).resolve().parent
A = sparse.load_npz(work / "A.npz").tocsr()
F = A.astype(np.float64)
N = A.shape[0]
eigs = [-48,-34,-30,-28,-27,-24,-22,-21,-20,-18,-16,-15,-14,-13,-12,-11,
        -10,-9,-8,-6,-5,-4,-3,-2,-1,1,2,3,4,5,6,8,9,10,11,12,13,14,15,16,
        18,20,21,22,23,24,26,27,28,29,30,32,34,35,36,38,39,40,42,43,44,
        48,50,52,54,55,60,62,64,68,75,78,90,120]
assert len(eigs) == 74
dims = [404250,168168,928746,448448,448448,250250,24024]
d = factorial(16) // gcd(factorial(16), *dims)
q = int(prevprime(2**45))
scale = d * pow(prod(-e for e in eigs) % q, -1, q) % q
# P_0 is the sum of the seven central character idempotents. d*P_0
# is integral even before passing to the double-coset coordinates.
order = np.random.default_rng(160334).permutation(N)
def project(start, stop):
    idx = order[start:stop]
    t = time.monotonic()
    V = np.zeros((N, len(idx)), dtype=np.float64)
    V[idx, np.arange(len(idx))] = scale if scale <= q//2 else scale-q
    for e in eigs:
        U = F @ V
        U -= e*V
        # All entries and intermediate sums are exact binary64 integers:
        # (120+120)*q/2 < 2**53. Subtract an integer multiple of q.
        U -= np.rint(U/q)*q
        V = U
    B = V.astype(np.int64)
    assert np.array_equal(B, V)
    residual = A @ B
    assert np.max(np.abs(residual)) < 2**63-1
    bad = np.flatnonzero(np.any(residual != 0, axis=0))
    if len(bad):
        print("columns with wrap:", idx[bad].tolist(), flush=True)
    good = np.all(residual == 0, axis=0)
    B = B[:,good]
    div = np.gcd.reduce(np.abs(B), axis=0)
    nz = div != 0
    B = B[:,nz] // div[nz]
    path = work / ("proj_%04d_%04d.npz" % (start,stop))
    np.savez_compressed(path, B=B, idx=idx[good][nz])
    print("range", (start,stop), "exact nonzero columns", B.shape[1],
          "max primitive coefficient", int(np.abs(B).max(initial=0)),
          "raw column gcds", np.unique(div).tolist(),
          "seconds", round(time.monotonic()-t,2), flush=True)
'''
(work / "project.py").write_text(src)
ns = {"__file__": str(work / "project.py")}
exec(compile(src, ns["__file__"], "exec"), ns)
print("projector denominator bound", ns["d"], "prime", ns["q"], flush=True)
ns["project"](0, 24)
```
