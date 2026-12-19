```python
from itertools import combinations
from math import comb
from shutil import which

types = tuple(map(int, "576766788800011122233344545"))

def census(w):
    n = len(w)
    pairs = list(combinations(range(n), 2))
    red = {p for p in pairs if (w[p[0]] - w[p[1]]) % 9 not in (0, 1, 8)}
    cycles, paths = [], []
    for a,b,c,d,e in combinations(range(n), 5):
        if all(x in red for x in ((a,b),(b,c),(c,d),(d,e),(a,e))):
            cycles.append((a,b,c,d,e))
    for a,b,c,d,e,f,g in combinations(range(n), 7):
        if all(x not in red for x in ((a,g),(b,g),(b,f),(c,f),(c,e),(d,e))):
            paths.append((a,g,b,f,c,e,d))
    mask = sum(1 << i for i,p in enumerate(pairs) if p in red)
    print("n", n, "type word", ''.join(map(str,w)), "red edges", len(red),
          "lex red mask", hex(mask), "MC5", len(cycles), "/", comb(n,5),
          "standard AP7", len(paths), "/", comb(n,7), flush=True)
    return cycles, paths

cycles, paths = census(types)
assert len(cycles) == 0 and len(paths) == 4
hits = set.intersection(*(set(p) for p in paths))
print("single vertices hitting every forbidden copy, one-based:", sorted(i+1 for i in hits))
for i in sorted(hits):
    assert census(types[:i]+types[i+1:]) == ([], [])

print("local proof-checking tools:", {x: bool(which(x)) for x in
                                      ("drat-trim","gratgen","lrat-check","c++")})
```
