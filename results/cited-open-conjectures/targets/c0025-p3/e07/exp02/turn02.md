```python
from collections import Counter
from fractions import Fraction
from math import factorial, lcm, prod
from pathlib import Path
from importlib.metadata import distributions
from sympy import factorint

def partitions(n, least=1):
    if not n:
        yield ()
    for k in range(least, n + 1):
        for tail in partitions(n - k, k):
            yield (k,) + tail

n = 1140000
h = factorial(12) // 2
g = n * h
counts = Counter()
for t in partitions(12):
    if (12 - len(t)) % 2 == 0:
        z = prod(k**a * factorial(a) for k, a in Counter(t).items())
        counts[lcm(*t)] += factorial(12) // z
assert sum(counts.values()) == h

# If f(x) is the number of fixed cosets, incidence counting gives
# delta = (1/|H|) * sum_{x in H} (1 - 1/f(x)).
# Every x in H fixes H. For order p^a, every non-singleton orbit of
# <x> has size divisible by p, so f(x) == n (mod p).
bound = Fraction()
terms = {}
for m, a in sorted(counts.items()):
    primes = list(factorint(m))
    if m == 1:
        fmin = n
    elif len(primes) == 1:
        p = primes[0]
        fmin = n % p or p
    else:
        fmin = 1
    term = Fraction(a, h) * (1 - Fraction(1, fmin))
    bound += term
    if term:
        terms[m] = term
        print("order, elements in A12, minimum fixes, delta contribution:",
              m, a, fmin, term)
small = sum(terms[m] for m in (5, 8, 9, 11))
for label, b in [("orders 5,8,9,11 alone", small), ("all terms", bound)]:
    d = -(-(g * b).numerator // (g * b).denominator)
    print(label, "lower bound:", b, "excess over target:", b - Fraction(89, 325),
          "certified D >=", d, "integer comparison:", 325*d - 89*g)

# Check for packaged offline tables even if the GAP executable is missing.
packages = []
for dist in distributions():
    name = dist.metadata.get("Name") or ""
    if any(s in name.lower() for s in ("gap", "atlasrep", "ctbllib", "sagemath", "oscar")):
        packages.append(name)
print("Relevant installed Python distributions:", sorted(packages))
patterns = ("**/ctospora.tbl*", "**/ctoalter.tbl*", "**/ctprimar.tbl*",
            "**/ctbl*hn*", "**/ctbllib*/PackageInfo.g", "**/HNG1-*")
workspace = Path.cwd()
if workspace != Path(workspace.anchor) and workspace != Path.home():
    print("Workspace table matches:",
          sorted({str(p) for pat in patterns for p in workspace.glob(pat)}))
for root in map(Path, ("/var/cache/apt/archives", "/opt/gap/pkg",
                       "/opt/sagemath/local/share/gap/pkg", "/usr/local/lib/gap/pkg")):
    if root.is_dir():
        print("Table packages in", root, sorted(p.name for pat in
              ("*ctbllib*", "gap-character-tables*", "*atlasrep*") for p in root.glob(pat)))
```
