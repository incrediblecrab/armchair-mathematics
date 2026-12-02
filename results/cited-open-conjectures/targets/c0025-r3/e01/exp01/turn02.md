```python
from pathlib import Path
from importlib.metadata import distributions
from shutil import which
from fractions import Fraction as F
from math import factorial, prod, lcm

for tool in ("magma", "julia", "wolframscript", "gp", "oscar", "gap.sh"):
    if which(tool):
        print("Available:", tool, which(tool))
for dist in distributions():
    hits = [str(p) for p in (dist.files or ())
            if any(k in str(p).lower() for k in
                   ("ctbllib", "ctosp", "ctprimar", "atlasrep", "thompson_moonshine"))]
    if hits:
        print("Packaged data:", dist.metadata["Name"], hits[:12])
for base in (Path.cwd(), Path("/usr/share/gap"), Path("/usr/local/share/gap"),
             Path("/opt/sagemath"), Path("/opt/gap")):
    if base.is_dir():
        for pattern in ("**/ctosp*.tbl*", "**/ctprimar.tbl*", "**/sporadic*.tbl*",
                        "**/ctbllib*/PackageInfo.g"):
            for p in base.glob(pattern):
                print("Table file:", p)

# Independent local calculation for Ly. Its involution centralizer H is
# 2.A11; write z for its central involution. Every even-order element has
# a unique involution in its cyclic subgroup. Thus its G-proportion is
# exactly the H-proportion of elements whose cyclic subgroup contains z.
# In the spin double cover, an involution of A11 with 2k transpositions
# has lifts squaring to z^k. Apply this to y^(order(y)/2) for even y.
def partitions(n, top):
    if n == 0:
        yield ()
    for i in range(1, min(n, top) + 1):
        for rest in partitions(n-i, i):
            yield (i,) + rest

even_G = F(0)
odd_H = F(0)
odd_H_fixed_bound = F(0)
for a in partitions(11, 11):
    if (11-len(a)) % 2:
        continue
    weight = F(2, prod(i**a.count(i)*factorial(a.count(i)) for i in set(a)))
    m = lcm(*a)
    if m % 2 == 0:
        q = sum(i//2 for i in a if (m//i) % 2 == 1)
        assert q % 2 == 0
        if q % 4 == 2:
            even_G += weight
    else:
        even_G += weight/2
        odd_H += weight/2
        # Each involution in C_A11(y) with 4 or 8 transpositions has
        # two involutive lifts, both commuting with the unique odd lift.
        # Enumerate just the cycle involutions acting on equal cycles:
        # exchange pairs of i-cycles, with i choices of offset per pair.
        ways = {0: 1}
        for i in set(a):
            k = a.count(i)
            nxt = {}
            for h in range(k//2+1):
                w = factorial(k)*i**h//(factorial(k-2*h)*2**h*factorial(h))
                for j, v in ways.items():
                    nxt[j+i*h] = nxt.get(j+i*h, 0) + w*v
            ways = nxt
        fixed_at_least = 1 + 2*sum(v for j,v in ways.items() if j and j%4 == 0)
        odd_H_fixed_bound += weight/(2*fixed_at_least)
        print("Ly odd lift:", a, "H-mass", weight/2, "commuting H-involutions", fixed_at_least)

# For odd h in H the mass of its G-class, summed over the distinct
# G-classes meeting H, is obtained by weighting its H-mass by
# 1/(number of G-involutions commuting with h), by counting fixed pairs.
lb = 1 - even_G - odd_H_fixed_bound
print("Ly even-order G-mass:", even_G, "odd H-mass:", odd_H)
print("Ly certified lower bound:", lb, "minus threshold:", lb-F(89,325))
```
