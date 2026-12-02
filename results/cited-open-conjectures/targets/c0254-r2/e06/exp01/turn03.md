```python
from pathlib import Path
from collections import defaultdict
path = Path("rooted-kernel-bz9gjsta") / "engine.py"
exec(compile(path.read_text(), str(path), "exec"))

expected = {2:36, 4:1971, 6:218241, 8:35732178, 10:5407965}
stats = defaultdict(lambda: [[0]*4, [0]*4])
kernel_ids, root_counts = defaultdict(set), defaultdict(int)
exceptions = []
for case in cases():
    n,s,r,E0 = case
    raw, orb = compute(case)
    kernel_ids[n].add(s)
    root_counts[n] += 1
    for target, vals in zip(stats[n], (raw,orb)):
        for j,x in enumerate(vals):
            target[j] += x
    if orb[1]:
        exceptions.append((n,s,r,orb[1]))
    if orb[3]:
        print("OBSTRUCTION at", n,s,r,orb,flush=True)

for n in expected:
    raw,orb = stats[n]
    assert sum(orb)==expected[n]
    assert sum(raw)==root_counts[n]*3**(3*n//2+1)
    print(n, "kernels",len(kernel_ids[n]),"root orbits",root_counts[n],
          "indexed assignments",raw,"decoration orbits",orb)
print("totals M-only F-only both neither",
      [[sum(stats[n][k][j] for n in expected) for j in range(4)] for k in range(2)])
print("rooted kernels having F-only assignments: (n, edges, root index, F-only orbits)",
      exceptions)
```
