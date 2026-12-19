```python
from pathlib import Path
from time import monotonic
import gc, sys
import numpy as np

work = Path("/tmp/wilson15-6honll3x")
sys.path.insert(0, str(work))
import pieri15 as p

sources = [mu for mu in p.parts(15) if mu[0] > 2 and len(mu) > 1 and mu[1] > 1]
assert len(sources) == 155

def filename(mu):
    return work / ("J_" + "_".join(map(str, mu)) + ".npz")

def check_diagonal(A, mu):
    D, B = p.bounds(mu)
    diag = np.zeros((B+1, D+1), dtype=np.int64)
    diag[0, 0] = 1
    for a, b in p.cells(mu):
        diag[b:, a:] -= diag[:B+1-b, :D+1-a].copy()
    assert np.array_equal(A[0], diag), ("wrong (1.1) diagonal", mu)

start = monotonic()
pairs = 0
for width in sorted({mu[0] for mu in sources}):
    group = [mu for mu in sources if mu[0] == width]
    Dmax = max(p.bounds(mu)[0] for mu in group)
    Bmax = max(p.bounds(mu)[1] for mu in group)
    engine = p.Engine(Dmax, Bmax)
    for mu in group:
        if filename(mu).exists():
            with np.load(filename(mu)) as f:
                A = f["A"]
        else:
            targets, A = engine.integral(mu)
            check_diagonal(A, mu)
            p.save(work, mu, A)
        check_diagonal(A, mu)
        pairs += len(A)
        if mu == (7,4,3,1):
            targets = [z for z in p.parts(15) if p.dominated(z, mu)]
            v = p.quotient(A, 2)
            active = [i for i in range(len(targets)) if np.any(v[i])]
            maxima = [i for i in active if not any(j != i and p.dominated(targets[i], targets[j])
                                                    for j in active)]
            print("secondary resonance", mu, "m=2 shift", 2*p.bounds(mu)[1],
                  "targets/zero", len(v), len(v)-len(active),
                  "positive/zero/negative scalars", *(int(np.sum(op)) for op in (v>0,v==0,v<0)),
                  flush=True)
            for i in maxima:
                nz = np.flatnonzero(v[i])
                print("maximal", targets[i], "start", int(nz[0]),
                      "coefficients", list(v[i, nz[0]:nz[-1]+1]), flush=True)
            for i,d in np.argwhere(v<0)[:1]:
                print("candidate", mu, -2, targets[i], int(d), 2*p.bounds(mu)[1], v[i,d], flush=True)
    del engine
    gc.collect()
    print("width", width, "sources", len(group), "cumulative pairs", pairs,
          "elapsed", round(monotonic()-start,1), flush=True)

assert all(filename(mu).is_file() for mu in sources)
print("generic reconstruction complete:", len(sources), "sources,", pairs,
      "dominated source-target pairs,", sum(p.bounds(mu)[0] for mu in sources),
      "finite-range source-parameter pairs")
```
