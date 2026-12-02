```python
from pathlib import Path
import sys, shutil
p = next(Path(".").glob("orbital_search_*/orb.py"))
sys.path.insert(0, str(p.parent.resolve()))
from orb import *
print("Installed algebra tools:", {x: shutil.which(x) for x in ("gap", "sage", "magma")}, flush=True)

M23 = M24.stabilizer(23)
M22 = M23.stabilizer(22)
assert (M23.order(), M22.order()) == (10200960, 443520)
def mask(C):
    return sum(1 << j for j in C)
def sext(T):
    return tuple(sorted([T]+[T^w for w in octads if T&w==T]))
sextets = sorted({sext(mask(C)) for C in combinations(range(24),4)})
trios = sorted({tuple(sorted((u,v,ALL^u^v))) for i,u in enumerate(octads)
                for v in octads[i+1:] if u&v==0})
assert (len(sextets),len(trios))==(1771,3795)

# Split each finite G-set into actual G-orbits, not just intersection-pattern types.
for name,G,nfree in [("M23",M23,23),("M22",M22,22)]:
    gs = [raw(g) for g in G.generators]
    # Reduce the generator list before traversing induced actions.
    small = []
    K = PermutationGroup([perm(I)])
    for g in gs:
        if not K.contains(perm(g)):
            small.append(g)
            K=PermutationGroup([perm(h) for h in small])
    assert K.order()==G.order()
    fs = [transform(g) for g in small]
    print(name,"generators",len(small),flush=True)
    for label,objects in [
        ("triples",[(mask(C),) for C in combinations(range(nfree),3)]),
        ("tetrads",[(mask(C),) for C in combinations(range(nfree),4)]),
        ("octads",[(w,) for w in octads]),
        ("dodecads",[(w,) for w in dodecads]),
        ("dodecad partitions",[(w,ALL^w) for w in dodecads if w<ALL^w]),
        ("sextets",sextets),("trios",trios)]:
        remaining=set(objects)
        while remaining:
            base=min(remaining)
            remaining.remove(base)
            q=[base]
            for z in q:
                for f in fs:
                    w=f(z)
                    if w in remaining:
                        remaining.remove(w)
                        q.append(w)
            screen(f"{name}/{label} base={base}", small, G.order(), base)
```

