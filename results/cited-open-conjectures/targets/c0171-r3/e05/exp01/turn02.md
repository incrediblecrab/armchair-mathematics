```python
from pathlib import Path
import numpy as np

out = Path("randic-cert-on6as0le").resolve()
script = out / "generate.py"
source = script.read_text()
old, new = "neg = -10**14", "neg = -(2**30)"
assert source.count(old) == 1
source = source.replace(old, new)
script.write_text(source)
exec(compile(source, str(script), "exec"), {"__name__": "__main__", "__file__": str(script)})

for K in (1, 2, 3):
    with np.load(out / f"k{K}.npz", allow_pickle=False) as f:
        I, T = f["interior"][:, 0], f["terminal"][:, 0]
        W, E, U, P = (f[x].astype(np.int64) for x in
                      ("transition", "ending", "potential", "prefix"))
        target = {1: -1044, 2: -1614, 3: -534}[K]
        violations = {}
        counts = {"ending": 0, "transition": 0, "root": 0}

        def check(kind, slack, context):
            slack = np.asarray(slack)
            counts[kind] += slack.size
            if slack.size and slack.min() < 0:
                ix = np.unravel_index(int(slack.argmin()), slack.shape)
                failure = (int(slack[ix]), context, tuple(map(int, ix)))
                if kind not in violations or failure[0] < violations[kind][0]:
                    violations[kind] = failure

        for b in range(K + 1):
            for j, width in enumerate(T):
                excess = int(width) - 1
                if excess == b or (K == 3 and excess > b):
                    check("ending", U[b] - E[..., j], (b, int(width)))
            for j, width in enumerate(I):
                remaining = b - (int(width) - 2)
                if remaining < 0 and K != 3:
                    continue
                q = max(0, remaining)
                # Slice the oldest axis explicitly; the successor drops it
                # and appends j. No Bellman update or convergence test here.
                for oldest in range(len(I)):
                    check("transition", U[b, oldest] - W[oldest, ..., j] - U[q, :, :, :, j],
                          (b, int(I[oldest]), int(width)))

        for r in range(1, 5):
            A = f[f"short{r}"].astype(np.int64)
            for ix in np.ndindex(A.shape):
                widths = tuple(int(I[j]) for j in ix[:-1]) + (int(T[ix[-1]]),)
                excess = sum(widths) + 1 - 2*r
                if excess == K or (K == 3 and excess > K):
                    check("root", target - A[ix], ("short", r, widths))

        for ix in np.ndindex(P.shape):
            widths = tuple(int(I[j]) for j in ix)
            b = K - sum(w - 2 for w in widths)
            if b >= 0 or K == 3:
                check("root", target - int(P[ix]) - int(U[(max(0, b),) + ix]),
                      ("long", widths, max(0, b)))

        print("Independent inequalities:", K, counts,
              "worst failure per kind:", violations, flush=True)
```
