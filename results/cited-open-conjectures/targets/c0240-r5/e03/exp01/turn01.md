```python
from collections import defaultdict
from math import gcd
from pathlib import Path

n = 28
units = [u for u in range(n) if gcd(u, n) == 1]

def affine_orbit(B):
    return {
        sum(1 << ((u*x + t) % n) for x in B)
        for u in units for t in range(n)
    }

proved = defaultdict(list)
for p in (1, 2):
    for h in range(1, 8):
        H = tuple(j for j in (1, 2, 3) if h & (1 << (j-1)))
        B = {x for x in range(n)
             if x % 4 in H or (x % 4 == 0 and x % 7 < p)}
        orbit = affine_orbit(B)
        proved[min(orbit)].append((p, H, len(orbit)))
        assert len(B) == 7*len(H) + p

print("Proved targets: canonical B (bit x = residue x), star size, (p,H,orbit size)")
for b, descriptions in sorted(proved.items()):
    print(f"0x{b:07x}", 1 << (n - b.bit_count()), descriptions)
print("Distinct proved affine orbits:", len(proved))

# Look for named inputs in the task directory, without reading unrelated files.
patterns = ("*shortlist*", "*three*seven*", "*three*of*7*", "*satellite*",
            "*m4*mask*", "*mask*m4*", "*m4*search*", "*search*m4*",
            "*search*output*", "*search*result*", "*generator*")
inputs = sorted({f.name for pat in patterns for f in Path(".").glob(pat)
                 if not f.is_symlink() and f.is_file()})
print("Named candidate shortlist/generator artifacts:", inputs)
```
