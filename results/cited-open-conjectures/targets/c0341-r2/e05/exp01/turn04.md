```python
import ctypes.util
import importlib.util
import itertools
from collections import Counter

print("Libraries:", {s:ctypes.util.find_library(s) for s in
                     ("z3","cdd","cddgmp","ppl","normaliz","gmp","glpk","qhull_r")})
print("Modules:", {s:bool(importlib.util.find_spec(s)) for s in
                   ("pysmt","ortools","cvxopt","igraph","numba","networkx")})

# Candidate all-k lift: peel two complementary palette columns on a cut.
# Enumerate the signed obstruction types. Suppressing a zero-length edge
# is not assumed, so only edges of length at least base+2 can be used.
E=[(i,(i+1)%5) for i in range(5)]+[(i,a) for a in (5,6) for i in range(5)]
ei={tuple(sorted(e)):i for i,e in enumerate(E)}
cuts={sum(1<<j for j,(u,v) in enumerate(E) if (s>>u^s>>v)&1) for s in range(64)}
C=set()
for h in range(3,8):
    for S in itertools.combinations(range(7),h):
        for p in itertools.permutations(S[1:]):
            if p[0]>p[-1]:continue
            t=(S[0],)+p
            es=[tuple(sorted((t[j-1],t[j]))) for j in range(h)]
            if all(e in ei for e in es):C.add(sum(1<<ei[e] for e in es))
assert len(C)==151 and len(cuts)==64
perms=[]
for a,d,s in itertools.product(range(5),(-1,1),(0,1)):
    f=[(a+d*i)%5 for i in range(5)]+[5+s,6-s]
    perms.append([ei[tuple(sorted((f[u],f[v])))] for u,v in E])
def perm(o,p):
    return sum(1<<j for i,j in enumerate(p) if o>>i&1)
def minimal(xs):
    out=[]
    for b in sorted(xs,key=int.bit_count):
        if not any((d&b)==d for d in out):out.append(b)
    return out

# A parity-independent sufficient inductive reduction: classify which
# edges have L<=2, ignoring other exact lengths. A minimal conflict B
# cannot be peeled only if it hits a short edge, or some odd cycle C with
# |C&B|>=3 has excess L(C)-(2k+3) < 2*(|C&B|-1).
# Count templates for the latter obstruction across symmetry+switching.
seen=set();hist=Counter()
for o in range(32768):
    if o in seen:continue
    orbit={perm(o,p)^b for p in perms for b in cuts}
    seen.update(orbit)
    Bs=minimal([o^b for b in cuts])
    Cs=[c for c in C if (c&o).bit_count()%2]
    witnesses=[sum((b&c).bit_count()>=3 for c in Cs) for b in Bs]
    hist[(min(b.bit_count() for b in Bs),len(Bs),
          min(witnesses),max(witnesses))]+=1
print("signed symmetry classes:",sum(hist.values()),"labeled covered:",len(seen))
for tau in range(6):
    rows=[(n,lo,hi,h) for (a,n,lo,hi),h in hist.items() if a==tau]
    if rows:print("tau, classes, range of minimal B counts, max cycle obstructions/B:",
                  tau,sum(h for n,lo,hi,h in rows),
                  (min(n for n,lo,hi,h in rows),max(n for n,lo,hi,h in rows)),
                  max(hi for n,lo,hi,h in rows))
```
