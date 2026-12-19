```python
from pathlib import Path
from itertools import combinations
from math import comb
import os, tarfile, zipfile

# Check whether the graph6 supplement was supplied inside a local archive.
cwd = Path.cwd()
shared = cwd in {Path(cwd.anchor), Path.home(), Path("/tmp"), Path("/private/tmp")}
markers = ("ord-ram-num", "parsed_graphs", "kissat_output", "2604.16188")
archives = []
for base, dirs, files in os.walk(cwd, followlinks=False):
    p = Path(base)
    dirs[:] = [d for d in dirs if not d.startswith(".") and not (p/d).is_symlink()
               and (not shared or p != cwd or any(m in d.lower() for m in markers))]
    for f in files:
        if shared and p == cwd and not any(m in f.lower() for m in markers):
            continue
        if f.lower().endswith((".zip", ".tar", ".tgz", ".tar.gz", ".tar.bz2", ".tar.xz")) and not (p/f).is_symlink():
            archives.append(p/f)
hits = []
for a in archives:
    if a.name.lower().endswith(".zip"):
        with zipfile.ZipFile(a) as z:
            names = z.namelist()
    else:
        with tarfile.open(a, "r:*") as t:
            names = t.getnames()
    relevant = [n for n in names if any(m in n.lower() for m in markers)
                or n.lower().endswith((".g6", ".graph6"))]
    if relevant:
        hits.append((str(a.relative_to(cwd)), len(relevant), relevant[:3]))
print("Archives checked:", len(archives), "supplement matches:", hits)

# Bounds applying to the published seed even without its mask.
k, ell = 5, 7
cap = (k-2)*(ell-1)  # In the cyclic red-neighbour scan, each of 3 path ranks is a blue clique.
def red_min(n):
    return comb(n, 2) - sum(n-i for i in range(1, ell-1))
def ceildiv(a, b):
    return (a+b-1)//b
for n in (28, 29):
    print("n, minimum red edges, guaranteed maximum-degree lower bound:",
          n, red_min(n), ceildiv(2*red_min(n), n))

# Fix a highest-red-degree vertex v. Count deletions retaining v that
# force incident flips just to reach the necessary repaired degree cap.
dmin = ceildiv(2*red_min(29), 29)
forced = []
for d in range(dmin, 29):
    losses = [int(x < d) + int(y < d) for x, y in combinations(range(28), 2)]
    forced.append([sum(d-loss >= cap+j for loss in losses) for j in (1, 2)])
print("Guaranteed deletion counts forcing >=1, >=2 flips incident to v:",
      [min(col) for col in zip(*forced)])

# With v retained, every red increasing 4-path in its cyclic neighbour
# scan must be hit by a zero-flip deletion. One path P exists; for each
# x in P another exists avoiding x, since d(v)-1 > cap. At most 4*4
# pairs hit them all. With v deleted, the remaining 28 still have an MC5.
assert dmin-1 > cap and 2*red_min(28) > 28*cap
keep_v_max = (k-1)**2 if dmin-2 <= cap else 0
drop_v_max = k
print("Upper bound on zero-flip deletions (keep v, drop v):", keep_v_max, drop_v_max)
print("Of 406 deletions, at least this many require a flip:",
      comb(29, 2)-keep_v_max-drop_v_max)
```
