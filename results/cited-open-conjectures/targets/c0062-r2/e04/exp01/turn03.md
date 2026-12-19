```python
from pathlib import Path
import sys, pickle
from time import monotonic

root = Path.cwd()
p = root / "rc_hhl_v1.py"
if not p.is_file():
    print("The module written in turn 2 did not persist in the working directory.")
else:
    sys.path.insert(0, str(root))
    import rc_hhl_v1 as r

    start = monotonic()
    original_hard = r.hard
    for n in (9, 10, 11, 12):
        rows = original_hard(n)
        dest = root / f"rc_num_{n}.pkl"
        A = pickle.loads(dest.read_bytes()) if dest.is_file() else {}
        sources = sorted({L for L, M, S, T in rows})
        for L in sources:
            group = [row for row in rows if row[0] == L]
            if all((L, M) in A for _, M, _, _ in group):
                continue
            if monotonic() - start > 240:
                break
            r.hard = lambda size, group=group: group
            A.update(r.gen(n))
            dest.write_bytes(pickle.dumps(A))
        r.hard = original_hard
        print("checkpoint", n, len(A), "/", len(rows),
              "numerator terms", sum(map(len, A.values())), flush=True)
        if len(A) != len(rows):
            break
```
