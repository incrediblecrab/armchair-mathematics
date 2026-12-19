```python
from math import prod, isqrt
from fractions import Fraction
from pathlib import Path
from concurrent.futures import ThreadPoolExecutor
import subprocess
import sys

G = 2**21 * 3**16 * 5**2 * 7**3 * 11 * 13 * 17 * 23 * 29
degrees = (57477, 249458)
assert G % 306936 == 0
print("|Fi24'| =", G, "|Fi23| =", G // 306936)

# A p-defect-zero ordinary irreducible vanishes on every p-singular class.
# This tests whether the proposed order-17 and order-23 checks can filter rows.
for d in degrees:
    factors = {}
    n = d
    for p in (2, 3, 5, 7, 11, 13, 17, 23, 29):
        while n % p == 0:
            factors[p] = factors.get(p, 0) + 1
            n //= p
    assert n == 1 and prod(p**a for p, a in factors.items()) == d
    print("degree", d, "factorization", factors, "defect-zero primes",
          [p for p in factors if (G // d) % p != 0])

# Both actual eigenspaces are rational: the adjacency matrix and its
# eigenvalues are rational. At prime order p their traces are integers
# congruent to their dimensions mod p. Column orthogonality at 29A/B
# bounds the sum of their squared traces by 29 minus the trivial row.
p = 29
B = isqrt(29 - 1)
pairs = [(a, b) for a in range(-B, B+1) for b in range(-B, B+1)
         if a*a + b*b <= 28 and
         all((d-t) % p == 0 for d, t in zip(degrees, (a, b)))]
print("order 29 admissible trace pairs:", pairs)
assert pairs == [(-1, 0)]
print("order 29 zero-class mass:", Fraction(2, 29))

# Check public software installation directories independently: the previous
# single timer did not establish which roots it actually reached.
roots = [Path(p) for p in ("/opt", "/usr/share", "/usr/lib", "/usr/local",
                           "/Applications", "/Library/Wolfram",
                           "/var/cache/apt/archives", "/var/cache/distfiles")]
if sys.prefix not in ("/", "/usr", str(Path.home())):
    roots.append(Path(sys.prefix))
roots = sorted({r.resolve() for r in roots if r.is_dir()})
roots = [r for r in roots if not any(s in r.parents for s in roots)]
patterns = ("*ctbllib*", "cto*.tbl*", "ctprimar.tbl*", "*fi24*", "*f24p1*",
            "*f3plus*", "*atlasrep*", "*sporadicgroup*", "gap-character-tables*",
            "gap-packages*.tar*", "gap-4*.tar*", "libgap.*", "gap.sh",
            "WolframKernel", "magma.exe")
def scan(root):
    pred = []
    for pattern in patterns:
        if pred:
            pred.append("-o")
        pred.extend(("-iname", pattern))
    cmd = ["find", str(root), "(", "-name", ".git", "-o", "-name", "Users",
           "-o", "-name", "home", "-o", "-name", "node_modules", ")", "-prune",
           "-o", "(", *pred, ")", "-print"]
    try:
        r = subprocess.run(cmd, capture_output=True, timeout=40)
        status, out = f"exit {r.returncode}", r.stdout
    except subprocess.TimeoutExpired as e:
        status, out = "partial (timeout)", e.stdout or b""
    return str(root), status, out.decode(errors="replace").splitlines()[:40]
with ThreadPoolExecutor(max_workers=3) as pool:
    for result in pool.map(scan, roots):
        print("table search:", *result)
```
