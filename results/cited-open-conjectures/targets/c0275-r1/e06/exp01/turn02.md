```python
from pathlib import Path
from functools import cache
from itertools import combinations
from collections import Counter
import shutil
import subprocess

# Look for a generically named local copy as well as an author-named file.
docs = [p for p in Path.cwd().rglob("*")
        if not p.is_symlink() and p.is_file()
        and p.suffix.lower() in {".pdf", ".tex", ".txt", ".html"}
        and not any(q in {".git", ".venv", "site-packages"} for q in p.parts)]
print("Local documents searched:", len(docs))
for p in docs:
    if p.suffix.lower() == ".pdf":
        if not shutil.which("pdftotext"):
            print("PDF requiring inspection:", p.name)
            continue
        r = subprocess.run(["pdftotext", "-layout", str(p), "-"],
                           capture_output=True, timeout=30)
        text = r.stdout.decode(errors="replace")
    else:
        text = p.read_text(errors="replace")
    if "welker" in text.lower() and "varchenko" in text.lower():
        print("Source candidate:", p.name)
        lines = text.splitlines()
        for i, line in enumerate(lines):
            if ("theorem" in line.lower() and
                any(k in " ".join(lines[i:i+10]).lower()
                    for k in ("varchenko", "topes", "multiplicit"))):
                print(" ".join(lines[i:i+10])[:1200])

# Test a way to verify locality without taking any per-face normalization on trust.
# At b_f=1, identify topes with the same deletion. A double fiber consists of
# two topes differing only at f; these fibers index the contraction. Subtract
# b_f times the positive row from the negative row in every double fiber.
# Each difference is divisible by 1-b_f^2. After dividing and setting b_f=1,
# subtract positive columns from negative columns in the same pairs. The two
# diagonal blocks are V(P\f) and V(P/f), and the top-right block is zero.
# Thus for nonempty S avoiding f the actual flat orders obey
# m_P(S)+m_P(S+f)=m_del(S)+m_con(S). A contraction with loops has no doubles.
# Recover all PROPER orders by this identity, then recover the FULL order using
# only the antipodal determinant degree. Do not feed any beta values into it.

names = "ABCDEFXYZa"
E = (1 << len(names)) - 1
def bits(x):
    while x:
        b = x & -x
        yield b
        x ^= b
def subs(x):
    s = x
    while True:
        yield s
        if not s:
            break
        s = (s-1) & x

# Underlying matroid of the resolved Pappus object in run 1.
lines = {"ABC", "DEF", "AEX", "BDX", "AFY", "CDY", "BFZ", "CEZ"}
bases = []
for inds in combinations(range(len(names)), 3):
    chars = {("A" if names[i] == "a" else names[i]) for i in inds}
    if len(chars) == 3 and not any(chars == set(l) for l in lines):
        bases.append(sum(1 << i for i in inds))
rank = [max((s & b).bit_count() for b in bases) for s in range(E+1)]
assert len(bases) == 101

@cache
def topes(c,l):
    return sum((-1)**(v.bit_count()+rank[c|v]-rank[c]) for v in subs(l))
@cache
def beta(c,l):
    d = rank[c|l]-rank[c]
    if not d:
        return 0
    return (-1)**(d-1)*sum((-1)**v.bit_count()*(rank[c|l]-rank[c|v])
                             for v in subs(l))
stats = Counter()

@cache
def recover(c,l):
    if not l or any(rank[c|f] == rank[c] for f in bits(l)):
        return {}
    stats["loopless nonempty labeled minors"] += 1
    m = {}
    for j in sorted((j for j in subs(l) if j and j != l), key=int.bit_count):
        if any(rank[c|j|a] == rank[c|j] for a in bits(l^j)):
            continue
        if j.bit_count() == 1:
            val = topes(c|j,l^j)  # number of double fibers, not half a face count
        else:
            vals = set()
            for f in bits(j):
                s = j^f
                vals.add(recover(c,l^f).get(s,0)
                         + recover(c|f,l^f).get(s,0) - m.get(s,0))
                stats["proper-flat merge equations"] += 1
            assert len(vals) == 1
            val = vals.pop()
        assert val >= 0
        m[j] = val
        assert val == topes(c|j,l^j)*recover(c,j)[j]
        stats["proper-flat locality comparisons"] += 1
    remaining = {topes(c,l)//2 - sum(v for j,v in m.items() if f & j)
                 for f in bits(l)}
    assert len(remaining) == 1
    m[l] = remaining.pop()
    assert m[l] == beta(c,l)
    stats["pointed full-flat degree equations"] += l.bit_count()
    return m

for c in subs(E):
    for l in subs(E^c):
        recover(c,l)
print(dict(stats))
m = recover(0,E)
label = lambda s: "".join(names[i] for i in range(len(names)) if s>>i&1)
print("Proper orders recovered WITHOUT beta; full order recovered by degree:",
      {label(j):v for j,v in m.items() if v})

# Cross-check against run 1's actual integer determinant interpolations.
observed = {"Aa":10, "ABCa":2, "AEXa":2, "AFYa":2, names:13,
            "B":10, "BDX":2, "BFZ":2, "C":10, "CDY":2, "CEZ":2,
            "D":10, "DEF":2, "E":10, "F":10, "X":12, "Y":12, "Z":12}
assert {label(j):v for j,v in m.items() if v} == observed
print("Agreement with all ten exact determinant slices:", True)
```
