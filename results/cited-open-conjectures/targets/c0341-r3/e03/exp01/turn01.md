```python
from pathlib import Path
from itertools import combinations
from collections import Counter

# Look for the prior run's case manifest or generator in the task directory only.
root = Path.cwd()
print("Task-directory entries:", sorted(p.name for p in root.iterdir())[:100])
for sub in ("data", "cases", "artifacts", "files"):
    p = root / sub
    if not p.is_symlink() and p.is_dir():
        print(sub, sorted(q.name for q in p.iterdir())[:100])

def perm(m, sign, shift):
    return sum(1 << ((sign*i + shift) % 7) for i in range(7) if m >> i & 1)

rim = [m for m in range(128) if not (m & perm(m, 1, 1))]
pairs = [sum(1 << j for j in c) for c in combinations(range(5), 2)]
laws = Counter()

def walk(seq):
    if len(seq) == 7:
        if not seq[-1] & seq[0]:
            # Five equally likely independent sets, one per palette color.
            law = tuple(sorted(sum(1 << i for i,v in enumerate(seq) if v >> c & 1)
                               for c in range(5)))
            assert all(m in rim for m in law)
            assert all(sum(m >> i & 1 for m in law) == 2 for i in range(7))
            laws[law] += 1
        return
    for v in pairs:
        if not seq or not seq[-1] & v:
            walk(seq + (v,))

walk(())
D = [(s,r) for s in (1,-1) for r in range(7)]
def orbit(law):
    return {tuple(sorted(perm(m,s,r) for m in law)) for s,r in D}

print("Rim masks by size:", sorted(Counter(m.bit_count() for m in rim).items()))
print("Labeled colorings:", sum(laws.values()), "distinct full five-color laws:", len(laws))
print("Palette multiplicities:", sorted(Counter(laws.values()).items()))
for law in sorted(laws):
    if law == min(orbit(law)):
        print("Dihedral representative (rim bitmasks):", law, "orbit size:", len(orbit(law)))
```
