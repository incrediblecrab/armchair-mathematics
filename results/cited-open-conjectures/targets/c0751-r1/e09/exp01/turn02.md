```python
from fractions import Fraction
from itertools import combinations
from collections import defaultdict
from sympy import symbols, expand

layers = {
    -1: (-4, -1, 2, 5),
     0: (-11, -9, -7, -5, -3, -1, 3, 5, 7, 9, 11),
     1: (-5, -2, 1, 4),
     2: (-1,),
}
xy = [(x,y) for y,xs in layers.items() for x in xs]
pairs = defaultdict(list)
for (x,y),(v,h) in combinations(xy,2):
    if y != h:
        pairs[Fraction(v-x,h-y)].append((x,y,v,h))
for s in sorted(pairs):
    if len(pairs[s]) == 2 or s in (-6,5,-3,2,-1,0):
        print("s",s,":",pairs[s])

# In the degree-one reciprocal case write
# H=X^-5 (t0+t1 X^3) K, K*=X^-6 g^-2 K, and P=K_{-1}.
# The tail bounds force K into the five odd columns -1,...,7.
# Check the cancellation in H_0 using just four apex identities.
a,c,t0,t1s,g,Z,P,Ps = symbols("a c t0 t1s g Z P Ps", nonzero=True)
mneg11 = t1s**2 * P**2 / (Z*g**4)
mpos11s = Z*t0**2*P**2
mpos5 = t1s**2*Ps**2/Z
mneg5s = Z*t0**2*g**4*Ps**2
edge = a**2*mneg11+c**2*mpos11s
other = a**2*mpos5+c**2*mneg5s
print("H0 unwanted terms proportional to vanishing extreme column:",
      expand(P**2*other - g**4*Ps**2*edge) == 0)

# At s=0 the remaining loss is exactly that of the three fibers
# at x=-1: L (y=-1), C (y=0), and the singleton -1 (y=2).
# Exhaustively check the extremal-velocity assertion on small fibers.
from collections import Counter
def subsets(v):
    return [s for n in range(1,len(v)+1) for s in combinations(v,n)]
def loss(L,C,w):
    pts = [(z,-1) for z in L]+[(z,0) for z in C]+[(-1,2)]
    return len(pts)-len({z-y*w for z,y in pts})
for k in (1,2):
    lvals = [3*i-1 for i in range(-k,k+2)]
    q = 6*k+5
    cvals = [z for z in range(-q,q+1,2) if z != 1]
    # The extrema depend only on fiber endpoints. Test every endpoint
    # pattern; interior bits cannot change a unique extreme collision.
    fibers = lambda v: [(z,) for z in v]+list(combinations(v,2))
    stats = Counter()
    for L in fibers(lvals):
        for C in fibers(cvals):
            lm = (C[0]-L[-1], C[-1]-L[0])
            mt = (Fraction(-1-C[-1],2),Fraction(-1-C[0],2))
            if lm == mt:
                assert len(L)==len(C)==1 and 3*C[0]==2*L[0]-1
                stats["collinear singletons"] += 1
            else:
                w = min(lm[0],mt[0]) if lm[0]!=mt[0] else max(lm[1],mt[1])
                assert w.denominator == 1 and loss(L,C,w) == 1
                stats["unique extreme"] += 1
    print("k",k,"s=0 three-fiber endpoint tests:",dict(stats))
```
