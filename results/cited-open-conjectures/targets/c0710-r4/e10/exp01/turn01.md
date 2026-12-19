```python
from pathlib import Path
from itertools import combinations
from collections import Counter
from math import gcd

files = sorted(str(p) for p in Path.cwd().glob("**/*")
               if p.is_file() and len(p.relative_to(Path.cwd()).parts) <= 3
               and any(w in p.name.lower() for w in
                       ("mask", "sext", "surviv", "cert", "pattern", "46812", "49226")))
print("Task-data filenames in cwd:", files[:100], "total:", len(files))

sq = {1, 2, 4}
tests = Counter()
for I in combinations(range(7), 6):
    for x in range(7):
        chars = {1 if (x+i) % 7 in sq else -1 for i in I if (x+i) % 7}
        tests[len(chars)] += 1
print("Number of character classes represented, over all (six residues,x):", dict(tests))

def canonical(S):
    g = gcd(*(i-S[0] for i in S))
    T = tuple((i-S[0])//g for i in S)
    return min(T, tuple(T[-1]-i for i in reversed(T)))

short = set()
for tail in combinations(range(1, 19), 5):
    S = (0,) + tail
    if len({i % 7 for i in S}) == 6:
        short.add(canonical(S))
sym = set()
for D in range(5, 57):
    for u,v in combinations(range(1, (D+1)//2), 2):
        S = (0,u,v,D-v,D-u,D)
        if len({i % 7 for i in S}) == 6:
            sym.add(canonical(S))
print("Primitive translation/reflection classes, eligible span <=18:", len(short))
print("Eligible symmetric classes, span <=56:", len(sym))
print("Smallest symmetric classes:", sorted(sym, key=lambda s:(s[-1],s))[:12])
```
