```python
from fractions import Fraction as Q
from itertools import combinations
from math import factorial, lcm, prod
from collections import Counter
from pathlib import Path
from shutil import which
from importlib.metadata import distributions

# Look for a locally installed table distribution even if GAP itself is absent.
print("Other algebra executables:", {x: which(x) for x in ("magma", "julia", "oscar", "gp")})
for dist in distributions():
    name = dist.metadata.get("Name", "").lower()
    if any(k in name for k in ("sporadic", "moonshine", "libgap", "ctbllib", "atlasrep")):
        print("Installed distribution:", name)
    for f in dist.files or ():
        if (f.name.startswith("cto") and ".tbl" in f.name) or "ctbllib" in str(f).lower():
            print("Table data:", dist.locate_file(f))
            break
for root, patterns in [
    (Path.cwd(), ("**/cto*.tbl*", "**/[Cc][Tt][Bb][Ll]*", "**/*[Mm]oonshine*", "**/*[Ss]poradic*")),
    (Path("/usr/share"), ("*/gap*/pkg/*[Tt][Bb][Ll]*", "gap*/pkg/*[Tt][Bb][Ll]*")),
    (Path("/var/cache/apt/archives"), ("gap-character-tables*", "gap-atlasrep*")),
    (Path("/opt"), ("*/share/gap/pkg/*[Tt][Bb][Ll]*", "gap*/pkg/*[Tt][Bb][Ll]*")),
]:
    for pat in patterns:
        for f in root.glob(pat):
            print("Possible table source:", f)

# Independent exact calculation for Ly from the ATLAS involution centralizer
# H = 2.A11. Every even-order element has a unique involution in its cyclic
# subgroup. Count it at THAT involution, not at every involution it fixes.
def partitions(n, lo=1):
    if n == 0:
        yield ()
    for k in range(lo, n + 1):
        for rest in partitions(n-k, k):
            yield (k,) + rest

def matchings(s):
    if not s:
        yield ()
        return
    a = s[0]
    for i in range(1, len(s)):
        for t in matchings(s[1:i] + s[i+1:]):
            yield ((a, s[i]),) + t

four_pairs = [frozenset(t) for s in combinations(range(11), 8) for t in matchings(s)]
even_mass = Q(0)
odd_fixer_upper = Q(0)
total = Q(0)
for lam in partitions(11):
    if (11-len(lam)) % 2:
        continue
    w = Q(2, prod(k**v * factorial(v) for k,v in Counter(lam).items()))
    total += w
    m = lcm(*lam)
    if m % 2 == 0:
        # sigma^(m/2) has j transpositions. Its lifts square to (-1)^(j/2)
        # in the spin cover. Both lifts of sigma power to the central
        # involution iff j = 2 mod 4.
        j = sum(k//2 for k in lam if (m//k) % 2)
        assert j % 2 == 0
        if j % 4 == 2:
            even_mass += w
    else:
        # One lift is odd and the other powers to the central involution.
        even_mass += w/2
        p = []
        for k in lam:
            a = len(p)
            p.extend(list(range(a+1, a+k)) + [a])
        # Each commuting four-transposition downstairs lifts to TWO
        # involutions. The odd lift of sigma cannot interchange those two.
        fixed = 1 + 2*sum(
            all(tuple(sorted((p[a], p[b]))) in pairs for a,b in pairs)
            for pairs in four_pairs
        )
        odd_fixer_upper += w/(2*fixed)
        print("Ly stabilizer odd cycle type", lam, "mass", w/2,
              "commuting involutions inside stabilizer", fixed)
assert total == 1
lb = 1-even_mass-odd_fixer_upper
print("Ly exact even-element proportion:", even_mass)
print("Ly odd-order fixer proportion at most:", odd_fixer_upper)
print("Ly delta at least:", lb, "lower bound minus target:", lb-Q(89,325))
```
