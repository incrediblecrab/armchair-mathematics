```python
import itertools as it
import math
from collections import Counter, defaultdict
from fractions import Fraction as Q
from functools import lru_cache

# Necessary equality test, independent of mesh resolution. Add all six
# tetrahedral edge axes to the menu. Each of the three opposite-edge
# matchings gives an actual cover of exactly the half-area benchmark.
# Which affine placements of the seven-point motif can charge exactly
# four distinct lines in ALL THREE covers? Work in motif coordinates,
# transforming the tetrahedron instead; allow arbitrary nonsingular maps.
F=((0,0,0),(1,0,0),(1,1,0),(2,1,0),(2,1,1),(0,1,1),(0,0,1))
def sub(a,b): return tuple(x-y for x,y in zip(a,b))
def mul(s,a): return tuple(s*x for x in a)
def dot(a,b): return sum(x*y for x,y in zip(a,b))
def cross(a,b):
    return (a[1]*b[2]-a[2]*b[1],a[2]*b[0]-a[0]*b[2],a[0]*b[1]-a[1]*b[0])
def prim(d):
    m=math.lcm(*(Q(x).denominator for x in d))
    a=tuple(int(x*m) for x in d)
    g=math.gcd(*a)
    if next(x for x in a if x)<0:g=-g
    return tuple(x//g for x in a)
pairs=defaultdict(list)
for i,j in it.combinations(range(7),2):
    pairs[prim(sub(F[j],F[i]))].append((i,j))
assert all(len(set(it.chain.from_iterable(v)))==2*len(v) for v in pairs.values())
triple=[d for d,v in pairs.items() if len(v)>=3]
print("histogram of numbers of parallel pairs:",dict(Counter(map(len,pairs.values()))))
print("directions covering three pairs:",triple)
assert len(triple)==1
# If at most four lines charge in each cover, at most ONE tetrahedral
# direction misses the motif's pair directions: its opposite must be the
# unique triple-pair direction. Relabel the missing edge BC. Then 0A,0B,
# 0C,AB,AC all hit. Normalize length along 0A, retaining a global sign.
# For 0B = r*b, a prescribed AB direction f fixes the ratio r uniquely.
ds=sorted(pairs)
neighbors=defaultdict(set)
for a,b,f in it.permutations(ds,3):
    n=cross(a,b)
    if dot(n,f)!=0:continue
    for i,j in it.combinations(range(3),2):
        det=a[i]*b[j]-a[j]*b[i]
        if det:
            alpha=Q(f[i]*b[j]-f[j]*b[i],det)
            beta=Q(a[i]*f[j]-a[j]*f[i],det)
            r=-beta/alpha
            assert prim(sub(mul(r,b),a))==f
            neighbors[a].add(mul(r,b))
            break

@lru_cache(None)
def cut_cost(d,e,side):
    # d and e are the two opposite edge directions. Increasing height
    # goes from the d-edge to the e-edge. Threshold position is free.
    n=mul(side,cross(d,e))
    h=[dot(n,p) for p in F]
    levels=sorted(set(h))
    rec=[]
    for k in range(len(levels)+1):
        left=[i for i in range(7) if k and h[i]<=levels[k-1]]
        right=[i for i in range(7) if i not in left]
        # All points in a plane tie and go to the same side. At an actual
        # threshold one can always use this convention without area cost.
        cost=len({cross(d,F[i]) for i in left})+len({cross(e,F[i]) for i in right})
        assert cost>=4
        rec.append((cost,tuple(left)))
    best=min(v for v,_ in rec)
    return best,[s for v,s in rec if v==best]

zero=(0,0,0)
matching=[(0,1,2,3),(0,2,1,3),(0,3,1,2)]
hist=Counter()
tight=[]
for a in ds:
    for b,c in it.combinations(sorted(neighbors[a]),2):
        if not dot(cross(a,b),c):continue
        for sign in (-1,1):
            V=(zero,mul(sign,a),mul(sign,b),mul(sign,c))
            costs=[];choices=[]
            for i,j,k,l in matching:
                d=prim(sub(V[j],V[i]));e=prim(sub(V[l],V[k]))
                side=dot(cross(d,e),sub(V[k],V[i]))
                assert side
                v,sets=cut_cost(d,e,1 if side>0 else -1)
                costs.append(v);choices.append(sets)
            hist[tuple(sorted(costs))]+=1
            if sum(costs)==12:tight.append((V,choices))
print("oriented normalized frames checked:",sum(hist.values()))
print("best achievable charges in the three cuts (ordered-frame counts):",sorted(hist.items()))
print("simultaneously tight frames:",len(tight))
for V,ch in tight[:8]:print("  frame",V,"admissible lower-side motif index sets",ch)

# If tight frames exist, classify the six unoriented edge axes in motif
# coordinates and which standard generating axes are among them.
gen={(1,0,0),(0,1,0),(0,0,1)}
types=Counter(tuple(sorted(prim(sub(v,w)) for v,w in it.combinations(V,2))) for V,_ in tight)
print("tight frame axis-sets:",len(types),"by number of generators present:",
      dict(Counter(len(gen.intersection(T)) for T in types)))
for T in list(types)[:10]:print(" ",T)
if not tight:
    print("Every motif overpays at least one line across the three sharp covers.")
    print("Consequently, if B=half benchmark and S=best singleton mass,")
    print("any seven-point plus singleton reward R satisfies 5R <= 3B+2S.")
```
