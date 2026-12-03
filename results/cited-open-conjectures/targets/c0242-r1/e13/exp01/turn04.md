```python
from math import comb
from pathlib import Path
from subprocess import run, TimeoutExpired
from time import monotonic

work = Path("/home/runner/work/_temp/w/row8266-join-rrr8yj3b")
solver = work / "solver"
assert solver.is_file(), "The turn-3 checkpoint directory was not retained."

def checkpoint(n):
    rows = (work / f"row{n}.state").read_text().splitlines()
    p, count = map(int, rows[0].split())
    assert len(rows) == count + 1
    words = []
    for row in rows[1:]:
        length, *support = map(int, row.split())
        assert len(set(support)) == len(support) == length
        assert all(0 < k <= n for k in support)
        words.append(tuple(sorted(support)))
    assert len(set(words)) == count
    return p, words

def audit_zero_extensions(n, words):
    m = n - 3
    c = [1]
    for k in range(m):
        c.append(-c[-1] * (m-k) // (k+1))
    hits = 0
    for support in words:
        if not support:
            continue
        W = [sum(c[k-s] for k in support if s <= k <= m+s) for s in range(4)]
        if W == [0]*4:
            masses = [(-1)**k * comb(n,k) for k in support]
            M = [sum(z*(n-2*k)**j for k,z in zip(support,masses)) for j in range(4)]
            assert M == [0]*4
            print("COUNTEREXAMPLE:", n, "support", support, "W", W, "M", M, flush=True)
            hits += 1
    print(n, "nonconstant zero-extension integer certificates:", hits, flush=True)

deadline = monotonic() + 282
for n in (8266,8267):
    p, words = checkpoint(n)
    print(n, "resuming after", p, "parents", len(words), flush=True)
    if p == 7759:
        print(n, "7759 nonzero partial supports:", [w for w in words if w], flush=True)
        audit_zero_extensions(n, words)
    if p != 3121 and words and monotonic() + 2 < deadline:
        try:
            run([str(solver), str(n), "3121"], cwd=work, check=True,
                timeout=deadline-monotonic())
        except TimeoutExpired:
            print(n, "time limit; unfinished join not counted", flush=True)
    p, words = checkpoint(n)
    print(n, "last completed prime", p, "remaining branches", len(words), flush=True)
    if p != 7759 and words:
        audit_zero_extensions(n, words)
```
