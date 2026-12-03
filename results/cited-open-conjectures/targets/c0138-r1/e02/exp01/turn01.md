```python
from pathlib import Path
from math import gcd, prod
from fractions import Fraction
from collections import Counter
import os
from sympy import factorint, divisors, isprime

# Transcribed from the two factored catalogs printed in the supplied paper.
tables = {
    "Table 1": [
        (2, 3**10*109, 23**5),
        (11**2, 3**2*5**6*7**3, 2**21*23),
        (19*1307, 7*29**2*31**8, 2**8*3**22*5**4),
        (283, 5**11*13**2, 2**8*3**8*17**3),
        (1, 2*3**7, 5**4*7),
        (13*19**6, 2**30*5, 3**13*11**2*31),
    ],
    "Table 3": [
        (2**14*11**8*29**3*1123*3631**2, 3**8*17**4*43**2*163**7, 7**28*9491),
        (2**37*3**12*9109**3, 5**13*13**15*2939, 7**23*11*793345871),
        (2**7*5**4*7**22, 19**4*37*47**4*53**6, 3**14*11*13**9*191*7829),
        (5**13*7**12*11**8*13, 2**13*3**30*113*2297*712573, 17**3*19**11*43**3*53**4),
        (5**6*257**10, 3**3*7*11**6*31*41**5*113**2*8342669, 2**77*17**3*199),
        (17**6*23*59**4*449, 3**16*5**10*97**2, 2**31*1481**3),
        (2**16*5**3*7**9*11**5*23*479*997, 3**17*17**5*19**2*61**6, 13*103**11*149**2),
        (13**4*17*227**2*257**3, 2**12*3**20*31**3, 5**19*29**2*53),
        (23**5*43**5*397, 3**33*5**3, 2**27*7*29*73**3*101),
        (5**9*7**2*11**8, 2**5*19**9*2819, 3*13**2*31**5*43**4),
    ],
}

candidates = []
for source, rows in tables.items():
    counts = Counter(input=len(rows))
    passed = []
    for i, (a, b, c) in enumerate(rows, 1):
        if not (0 < a < b and a+b == c and gcd(a, b) == 1):
            print("TRANSCRIPTION NEEDS CHECK:", source, i, "a+b-c =", a+b-c)
            continue
        F = [{int(l): int(e) for l, e in factorint(x).items()} for x in (a, b, c)]
        assert all(prod(l**e for l,e in f.items()) == x and all(isprime(l) for l in f)
                   for f, x in zip(F, (a,b,c)))
        N = prod(prod(f) for f in F)
        counts["validated"] += 1
        if b*b <= N**3:
            continue
        passed.append(i)
        counts["pass_radical_filter"] += 1
        for H, T, hf, tf in ((b,c,F[1],F[2]), (c,b,F[2],F[1])):
            for s in map(int, divisors(gcd(*hf.values()))):
                if s < 4:
                    continue
                counts["power_assignments"] += 1
                p = prod(l**(e//s) for l,e in hf.items())
                q = prod(l**(e//s) for l,e in tf.items())
                k = T//q**s
                assert H == p**s and T == k*q**s and gcd(p,k*q) == 1
                if k == 1:
                    counts["rational_rejected"] += 1
                    continue
                assert p*q > 1 and any(e % s for e in tf.values())
                P = a*p*k*q
                assert P % N == 0 and a*b*c % P == 0
                R = Fraction(b*b, P**3)
                # Exact |k^(1/s)-p/q| < 1/(2q^2) certificate, sufficient for convergence.
                legendre = (2*p*q-1)**s < k*(2*q*q)**s < (2*p*q+1)**s
                candidates.append((R, source, i, s, p, q, k, H-T, P, N, legendre))
                counts["wins"] += int(R > 1)
                if R > 1:
                    assert legendre
    print(source, dict(counts), "passing row indices:", passed)

for r in sorted(candidates, reverse=True):
    print("R,source,row,s,p,q,k,d,P,N,Legendre:", r)
assert any(r[0] == Fraction(4782969,10609624) and r[3:9] == (5,23,9,109,2,45126)
           for r in candidates)

# Discover additional offline catalog files in the task directory only.
root = Path.cwd()
matches = []
if root not in (Path(root.anchor), Path.home()):
    for directory, dirs, names in os.walk(root, followlinks=False):
        dirs[:] = [d for d in dirs if not d.startswith(".") and
                   d not in {"__pycache__", "node_modules", "site-packages", "venv"}]
        for name in names:
            path = Path(directory, name)
            if path.is_symlink() or name.startswith("."):
                continue
            if (any(t in name.lower() for t in ("abc", "triple", "catalog", "smit", "weger", "nitaj"))
                or path.suffix.lower() in {".csv",".tsv",".txt",".dat",".jsonl",".gz",".bz2",".xz",".zip",".sqlite",".parquet"}):
                matches.append(str(path.relative_to(root)))
print("Additional local data-file candidates:", len(matches), sorted(matches)[:100])
```
