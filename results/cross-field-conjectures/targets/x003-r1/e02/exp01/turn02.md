```python
from itertools import product, combinations
from functools import lru_cache
from math import gcd

L = tuple(m for m in product(range(-2,3), repeat=3) if m > (0,0,0) and gcd(*m)==1)
assert len(L)==49
def dot(x,y): return sum(a*b for a,b in zip(x,y))
def cross(x,y): return tuple(x[(i+1)%3]*y[(i+2)%3]-x[(i+2)%3]*y[(i+1)%3] for i in range(3))
def cof(A): return tuple(cross(A[(i+1)%3],A[(i+2)%3]) for i in range(3))
def mv(A,m): return tuple(dot(row,m) for row in A)
def sub(x,y): return tuple(a-b for a,b in zip(x,y))
def neg(x): return tuple(-a for a in x)
def one(x): return sum(map(abs,x))

centers = [
 ("22", [[78357,397083,-287523],[363473,-102925,-556190],[-764024,500008,-252425]], 10**6),
 ("33", [[-372403,369297,-151154],[-319215,-500000,-579990],[-308690,-130703,268856]], 10**6),
 ("23", [[-669537,235060,-364486],[-664579,-294288,-433961],[665884,-471298,-210516]], 10**6),
 ("32", [[-268962,318550,768962],[649530,-231394,-798965],[81509,450767,-432075]], 10**6),
 ("34", [[72083,-232336,-303706],[-403730,-500006,201871],[-524187,267671,-505577]], 10**6),
 ("43", [[-257820,45787,182075],[-195541,-799998,332242],[546639,-209780,514317]], 10**6),
 ("exact73",[[3,-2,1],[-2,1,3],[1,3,-2]],6),
 ("exact65",[[-4,4,-2],[-4,-6,-7],[-4,-2,3]],12),
 ("exact63",[[6,3,-5],[6,-3,10],[-6,12,-3]],18),
 ("exact43",[[-17,-8,-5],[-5,-8,-14],[-4,8,-7]],24),
 ("exact33",[[-6,-13,27],[8,23,-9],[-30,-8,-6]],42),
 ("exact41",[[183388,-500000,519369],[-318473,-207769,-410329],[501861,-292231,-70302]],10**6),
 ("exact31",[[240828,93180,305702],[260955,519310,-501249],[501783,-387510,-195547]],10**6),
 ("exact53",[[2,-7,-9],[-12,-15,6],[-16,8,-15]],30),
 ("exact51",[[21,14,11],[-14,-3,19],[-1,-19,-8]],36),
 ("exact56",[[15,-5,10],[-3,-15,-6],[12,-10,-16]],30),
 ("exact54",[[-9,-7,13],[-13,-3,-7],[-2,-14,6]],24),
 ("exact61",[[5,-9,-7],[-4,-5,10],[-9,4,-1]],18),
 ("exact52",[[9,-16,-12],[-6,-9,17],[-15,7,-1]],30),
 ("exact72",[[5,-9,-6],[-4,-2,1],[3,-1,5]],12),
 ("exact64",[[3,6,-1],[6,3,7],[-3,3,4]],12),
 ("exact62",[[-8,-4,9],[4,6,7],[12,-14,8]],24),
 ("exact46",[[-6,-10,2],[2,6,10],[10,-2,-6]],18),
 ("exact23",[[15,-11,10],[11,-5,-10],[-5,-15,-10]],30),
 ("exact45",[[-6,-10,-10],[-19,-10,16],[-7,10,-4]],30),
 ("exact42",[[18,25,-19],[-24,4,-15],[6,19,14]],48),
]

# The two groups below have all pairings m.n = 1 and affine dimensions
# summing to two. Their affine hulls have parallel nearest points, with
# dot product 1. Require those points to lie in the convex hulls and
# the norm to be affine separately on each hull.
def groups(A):
    C=cof(A)
    labs=[sorted(L,key=lambda m: (one(mv(H,m)),m))[:15] for H in (A,C)]
    def incident(ms,n):
        return [m if dot(m,n)==1 else neg(m) for m in ms if abs(dot(m,n))==1]
    def orth(H,g):
        return all(min(v)>=0 or max(v)<=0 for v in zip(*(mv(H,m) for m in g)))
    for side in (0,1):
        H=(A,C)[side]
        for n in labs[1-side]:
            for tri in combinations(incident(labs[side],n),3):
                if not orth(H,tri): continue
                rows=cof(tri)
                d=dot(tri[0],rows[0])
                if not d: continue
                if d<0: rows=tuple(map(neg,rows))
                # Triangular cone containment: coordinates of the singleton
                # in the opposite physical basis have these three dot signs.
                pairs=tuple((1-side,r,n) for r in rows)
                yield ((tri,(n,)) if side==0 else ((n,),tri)),pairs
    for a,b0 in combinations(labs[0],2):
        for b in (b0,neg(b0)):
            if not orth(A,(a,b)): continue
            ns=[n for n in incident(labs[1],a) if dot(n,b)==1]
            for c,d in combinations(ns,2):
                if orth(C,(c,d)):
                    yield ((a,b),(c,d)), ((0,a,sub(a,b)),(0,b,sub(b,a)),
                                           (1,c,sub(c,d)),(1,d,sub(d,c)))

def box_checker(A,R):
    C=cof(A)
    # R contains the independent entry radii. Bound cofactor errors by
    # expanding the two products in each 2x2 minor around their centers.
    def prod_err(i,j,k,l):
        return abs(A[i][j])*R[k][l]+abs(A[k][l])*R[i][j]+R[i][j]*R[k][l]
    def minor_err(i,j):
        k,l=(i+1)%3,(i+2)%3
        a,b=(j+1)%3,(j+2)%3
        return prod_err(k,a,l,b)+prod_err(k,b,l,a)
    E=tuple(tuple(minor_err(i,j) for j in range(3)) for i in range(3))
    @lru_cache(None)
    def vec(s,m):
        H,T=(A,R) if s==0 else (C,E)
        x=mv(H,m); r=mv(T,tuple(map(abs,m)))
        return tuple((v-e,v+e) for v,e in zip(x,r))
    @lru_cache(None)
    def orth(s,g):
        if len(g)==1: return True
        return all(min(x[0] for x in vs)>=0 or max(x[1] for x in vs)<=0
                   for vs in zip(*(vec(s,m) for m in g)))
    @lru_cache(None)
    def positive(s,a,b):
        return sum(min(x*y for x in u for y in v) for u,v in zip(vec(s,a),vec(s,b)))>=0
    return lambda G,T: orth(0,G[0]) and orth(1,G[1]) and all(positive(*test) for test in T)

for name,H,s in centers:
    denom=s*2**18
    A=tuple(tuple(x*2**18 for x in row) for row in H)
    point=box_checker(A,((0,0,0),)*3)
    good=[(G,T) for G,T in groups(A) if point(G,T)]
    which=None
    for k in range(4,19):
        radius=denom//2**k
        box=box_checker(A,((radius,)*3,)*3)
        which=next((G for G,T in good if box(G,T)),None)
        if which is not None: break
    print(name, "point certificates", len(good), "certified radius",
          ("2^-"+str(k) if which else "none"), "primal/dual groups", which, flush=True)
```
