```python
from itertools import combinations, permutations
from collections import Counter
from time import monotonic
from pysat.solvers import Solver
from pysat.formula import IDPool

# Turn 9's two unresolved skeletons are unions of two blue lines with a
# common blue point O. The seven red+h points are at infinity. Both blue
# lines must have marked directions: if one were exceptional, it would
# meet every other blue secant, whereas exceptional secants are disjoint
# in their blue labels and Ungar requires at least three. In coordinates
# on the two axes through O, the cross-directions are ratios y_j/x_i.
# Only five non-axis directions are marked; the unmarked cross-pairs
# form a matching, with at most four edges (at most two per red center).
#
# For (5,5) off-origin points, a full row exists, giving a five-element
# set S of ratios. Each row is a multiple of S overlapping S in >=4.
# For (6,4), each of the four rows contains all five marked ratios.
# Consequently four different scalar copies of S fit inside six points,
# again giving overlap >=4 relative to the first copy. If |t|!=1 and
# |S intersect tS|>=4, multiplication by t decomposes S into at most
# one path: S=c*{1,t,t^2,t^3,t^4}. Otherwise only +1,-1 are available.
# Enumerate the exact possible overlaps on the signed exponent lattice;
# any multiplier with nonempty overlap is a signed power of |t|.
for neg in (0,1):
    S={(i,(i*neg)%2) for i in range(5)}
    shifts=[(d,e) for d in range(-4,5) for e in range(2)
            if len(S & {(i+d,j^e) for i,j in S})>=4]
    print("GP sign",(-1)**neg,"all multipliers with overlap >=4",shifts,flush=True)
    assert len(shifts)<4

# The only other b=11 intersections of the completed SAT and one-mark
# screens (turns 6,7) have red+h skeleton (252,263) and k=6, v=5,9,11.
# Send the six collinear reds to infinity. Their line contains exactly
# one blue z. Its direction is called horizontal. A,B,h are the three
# remaining marks, on one vertical line. Every finite blue is on one
# of the five nonvertical red-direction rays from exactly one of A,B.
# Every horizontal row of blues must contain A,B or h to witness the
# secant to z. Test allowable projection orders at all six red slopes.
V0=[(35,44,69,90,134,265,276,529,2016),
    (35,69,137,273,542,2016),(63,2016)]
def bits(t):
    return [i for i in range(11) if t>>i&1]
def flats(V):
    return tuple(V)+tuple(t for i,j in combinations(range(11),2)
        for t in [(1<<i)|(1<<j)] if not any(t&f==t for f in V))
def problem(V,z,rows,centers,vert):
    # rows in increasing height. Point labels 11=A,12=B,13=h.
    # Projection x-d*y: lower row precedes upper row at d=-infinity.
    F=flats(V)
    hgt={u:i for i,(r,p) in enumerate(zip(rows,centers)) for u in bits(r)+[p]}
    pts=sorted(hgt)
    pool=IDPool(); c=[]
    def amo(v):
        c.extend([[-a,-b] for a,b in combinations(v,2)])
    def one(v):
        c.append(v); amo(v)
    def slot():
        v=[pool.id() for _ in range(13)]
        one(v)
        return v
    def key(a,b): return tuple(sorted((a,b)))
    slots={}
    nonhor=[]
    for f in F:
        if f>>z&1: continue
        v=slot(); nonhor.append((f,v))
        for a,b in combinations(bits(f),2):
            assert hgt[a]!=hgt[b]
            slots[key(a,b)]=v
    central=[pool.id() for _ in range(13)]
    c.extend(([central[vert]],*([-a] for i,a in enumerate(central) if i!=vert)))
    for a,b in combinations(pts,2):
        if hgt[a]==hgt[b] or (a,b) in slots: continue
        if a>=11: slots[a,b]=central
        else: slots[a,b]=slot()
    odd=range(1,13,2)
    for a in range(11,14):
        for d in odd:
            v=[slots[key(a,b)][d] for b in pts if b<11 and hgt[a]!=hgt[b]]
            if d==vert or a==13: c.extend([[-x] for x in v])
            else: one(v)
    for b in pts:
        if b>=11: continue
        one([slots[key(a,b)][d] for a in (11,12) if hgt[a]!=hgt[b] for d in odd if d!=vert])
        for d in odd:
            amo([v[d] for f,v in nonhor if f>>b&1])
    # At every nonregular blue secant the third row must supply a
    # finite mark. A mark and a given blue determine only one secant.
    uses={}
    for f,v in nonhor:
        P=bits(f)
        rem=set(range(3))-{hgt[b] for b in P}
        ex=pool.id()
        for d in range(13): c.append([-v[d],-ex if d%2 else ex])
        if not rem:
            c.append([-ex]); continue
        assert len(P)==2 and len(rem)==1
        a=centers[rem.pop()]
        for b in P:
            uses.setdefault((a,b),[]).append(ex)
            for d in range(0,13,2): c.append([-v[d],slots[key(a,b)][d]])
    for use in uses.values(): amo(use)
    # Strict total orders on both sides of each regular slope. Encode
    # order variables by thresholding a pair's unique crossing slot.
    ords={}
    for a,b in combinations(pts,2):
        if hgt[a]==hgt[b]:
            o=pool.id(); ords[a,b]=[o]*12
        else:
            row=[]
            for cut in range(12):
                o=pool.id(); row.append(o if hgt[a]<hgt[b] else -o)
                for d,x in enumerate(slots[a,b]): c.append([-x,o if d>cut else -o])
            ords[a,b]=row
    for a,b,g in combinations(pts,3):
        for u,v,w in set(zip(ords[a,b],ords[b,g],ords[a,g])):
            c.extend(([-u,-v,w],[u,v,-w]))
    return c

start=monotonic()
for vi,V in zip((5,9,11),V0):
    F=flats(V); stats=Counter(); alive=[]
    for z in range(11):
        R=tuple(f^(1<<z) for f in F if f>>z&1)
        if len(R)>3: continue
        R+=tuple(0 for _ in range(3-len(R)))
        # A/B interchangeable and the height coordinate can be reversed.
        # Put h in the middle or at the top; in the former case the two
        # remaining rows can still be exchanged.
        for rows in set(permutations(R)):
            for centers in [(11,13,12),(11,12,13)]:
                if centers[1]==13 and rows[0]>rows[2]: continue
                # Reflection x -> -x reverses slope order.
                for vert in (1,3,5):
                    c=problem(V,z,rows,centers,vert)
                    with Solver(name='cadical195',bootstrap_with=c) as solver:
                        solver.conf_budget(18000)
                        res=solver.solve_limited()
                    stats[str(res)]+=1
                    if res is not False: alive.append((z,rows,centers,vert,res))
    print("b=11 red (252,263), blue index",vi,"sampled-order tests",dict(stats),
          "not excluded",alive,"elapsed",round(monotonic()-start,1),flush=True)
```
