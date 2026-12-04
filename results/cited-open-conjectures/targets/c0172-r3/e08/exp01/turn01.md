```python
from pathlib import Path
from shutil import which
import os

print("Tools:", {s: which(s) for s in ("plantri", "g++", "clang++", "geng")})
print("Working directory entries:", sorted(os.listdir("."))[:80])

src = '''
from itertools import combinations
from collections import defaultdict
from pysat.solvers import Solver

def edges(t):
    return tuple(combinations(sorted(t), 2))

def incidence(F):
    ef = defaultdict(list)
    for i,t in enumerate(F):
        for e in edges(t):
            ef[e].append(i)
    return ef

def cover(F, outer=None):
    # F contains only bounded faces for a disk; for a sphere it includes all faces.
    ef = incidence(F)
    V = sorted({v for e in ef for v in e})
    N = {v: {w for e in ef if v in e for w in e if w != v} for v in V}
    protected = set(edges(outer)) if outer is not None else set()
    protected.update(tuple(sorted(n)) for n in N.values() if len(n) == 2)
    elig = {e:i+1 for i,e in enumerate(e for e,fs in ef.items()
            if len(fs)==2 and e not in protected and len(set(F[fs[0]])|set(F[fs[1]]))==4)}
    with Solver(name='g3') as s:
        for v in V:
            if len(N[v]) >= 3:
                s.add_clause([i for e,i in elig.items() if v in e])
        for t in F:
            for a,b in combinations([elig[e] for e in edges(t) if e in elig],2):
                s.add_clause([-a,-b])
        if not s.solve():
            return None
        pos = set(s.get_model() or [])
    C = {e for e,i in elig.items() if i in pos}
    assert all(len(N[v]) < 3 or any(v in e for e in C) for v in V)
    assert all(len(set(edges(t)) & C) <= 1 for t in F)
    assert not C & protected
    return sorted(C)

def bipyramid(k):
    return [(p,i,(i+1)%k) for p in (k,k+1) for i in range(k)]
'''
Path("flipstudy.py").write_text(src)
from flipstudy import bipyramid, cover
F = bipyramid(14)
C = cover(F, F[0])
print("Order-16 double wheel, marked outer face", F[0], "cover:", C)
print("All 28 markings covered:", all(cover(F,t) is not None for t in F))
```
