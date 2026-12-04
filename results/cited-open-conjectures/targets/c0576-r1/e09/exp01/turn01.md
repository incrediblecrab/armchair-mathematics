```python
from itertools import combinations, permutations, product
from pathlib import Path
import tempfile, os, shutil, sys, math
root = Path(tempfile.mkdtemp(prefix="vamos13_", dir=".")).resolve()
print("Work directory:", root)
core = r'''
from itertools import combinations, permutations, product
from math import comb
E=255
def mask(s): return sum(1<<(int(x)-1) for x in s)
def name(S): return ''.join(str(i+1) for i in range(8) if S>>i&1)
def sub(S,T): return S&T==S
def C2(n): return n*(n-1)//2
def C3(n): return n*(n-1)*(n-2)//6
points=[1<<i for i in range(8)]
pairs=[mask(s) for s in ("15","26","37","48")]
quads={i|j for i,j in combinations(pairs,2)}-{mask("1357")}
lines=[i|j for i,j in combinations(points,2)]
planes=sorted(quads|{i|j|k for i,j,k in combinations(points,3) if not any(sub(i|j|k,H) for H in quads)})
flats=[0]+points+lines+planes+[E]
intervals=[(U,G) for U in flats for G in flats if U!=G and sub(U,G)]
def mapmask(S,p): return sum(1<<p[i] for i in range(8) if S>>i&1)
auts=[p for p in permutations(range(8)) if {mapmask(H,p) for H in quads}==quads]
orbits=[]
for T in sorted(planes,key=name):
    if not any(T in o for o in orbits): orbits.append({mapmask(T,p) for p in auts})
reps=[min(o,key=name) for o in orbits]
def ins(T): return [L for L in lines if sub(L,T)]
def local_ok(T,b,m):
    # Exact for the three- or four-point plane: fractional matching extremes
    # are disjoint edges and half-odd-cycles (only triangles can occur here).
    I=ins(T)
    if any(sum(b[L] for L in I if L&p)>m for p in points if p&T): return False
    if any(b[i]+b[j]>m for i,j in combinations(I,2) if not i&j): return False
    return all(sum(b[L] for L in ins(U))<=2*m for U in planes3(T))
def planes3(T): return [sum(t) for t in combinations([p for p in points if p&T],3)]
'''
(root/"core.py").write_text(core)
sys.path.insert(0,str(root))
from core import *
print("flats, intervals, automorphisms:", len(flats),len(intervals),len(auts))
print("orbit representatives:",[(name(T),len(o)) for T,o in zip(reps,orbits)])
print("available backends:", {x: shutil.which(x) for x in ("g++","clang++","z3","scip","highs")})
import importlib.util
print("packages:", {x:bool(importlib.util.find_spec(x)) for x in ("ortools","z3","pysat","numba","scipy")})

# Exactly compress the entire m=12 shard, retaining even asymmetric classes.
# Outside T, a plane meeting T in at most one point has c<=1 by packing
# on [T intersect H,E]. For each L in T the other planes through L
# have c=b_L+g_H, g_H>=0, sum(g_H)<=1, by [L,E].
# Every exterior line has b<=1 by packing on [T intersect L,E].
# Thus exterior lines have C2=C3=0. The contribution for internal L
# and all non-T planes meeting T in L is independently checked below.
for T in reps:
    ext=[L for L in lines if not sub(L,T)]
    assert all((L&T).bit_count()<=1 for L in ext)
    terms=set()
    for L in ins(T):
        others=[H for H in planes if H!=T and sub(L,H)]
        assert all(H&T==L for H in others)
        k=1+len(others)
        for b in range(13):
            for j in range(-1,len(others)):
                cs=[b+int(i==j) for i in range(len(others))]
                delta=13+(k-1)*b-12-sum(cs)
                terms.add((1-delta)*C2(b)+(k-1)*C3(b)-sum(C3(c) for c in cs))
    assert terms=={0}
    assert all((H&T).bit_count()<=2 for H in planes if H!=T)
    print("a=13 m=12",name(T),"possible P:",[C3(12)-C3(12)+v for v in terms])
```

