```python
from itertools import combinations
from collections import Counter

# Cells (x,y) = 3*x+y, rows = 9+x, columns = 12+y, u = 15.
V = range(16)
edges = list(combinations(V, 2))
idx = {e:i for i,e in enumerate(edges)}
def edge(a,b):
    return idx[tuple(sorted((a,b)))]
def translate(a,b):
    return ([3*((x+a)%3)+(y+b)%3 for x in range(3) for y in range(3)]
            + [9+(x+a)%3 for x in range(3)] + [12+(y+b)%3 for y in range(3)] + [15])
Q = ([3*((-y)%3)+x for x in range(3) for y in range(3)]
     + [12+x for x in range(3)] + [9+(-y)%3 for y in range(3)] + [15])
def edgeperm(p):
    return [edge(p[a],p[b]) for a,b in edges]
def move(F,p):
    return frozenset(p[e] for e in F)
X,Y,H = map(edgeperm,[translate(1,0),translate(0,1),Q])

fixed = frozenset(edge(a,b) for a,b in [(15,10),(10,9),(9,11),(11,15)])
rest = set(V)-{15,9,10,11}
todo = {edge(a,b) for a,b in combinations(sorted(rest),2)}
orbs = []
while todo:
    i = min(todo)
    O = frozenset((i,Y[i],Y[Y[i]]))
    assert len(O) == 3
    orbs.append(O)
    todo -= O
def degrees(F):
    return sum((1 << (4*a)) + (1 << (4*b)) for a,b in (edges[i] for i in F))
target = sum(2 << (4*a) for a in rest)
d = list(map(degrees,orbs))
seeds = [fixed.union(*(orbs[i] for i in c))
         for c in combinations(range(len(orbs)),4) if sum(d[i] for i in c)==target]
assert len(seeds)==397 and all(move(F,Y)==F for F in seeds)
def roworbit(F):
    F1 = move(F,X)
    return (F,F1,move(F1,X))
def intersections(A,B):
    return all(len(a & b)==2 for a in A for b in B)
R = [roworbit(F) for F in seeds if all(len(a&b)==2 for a,b in combinations(roworbit(F),2))]
C = [tuple(move(a,H) for a in A) for A in R]

# Literal Lemma 2.7 equations. Bit 0 is the RHS; every flag on
# every developed block has its own variable, including pencil flags.
pencil = [frozenset([120]+[i for i,e in enumerate(edges) if v in e]) for v in V]
def rectangle(i,j,S,T):
    a,b = S&T
    return (1 | (1 << (1+121*i+a)) | (1 << (1+121*i+b))
              | (1 << (1+121*j+a)) | (1 << (1+121*j+b)))
def extend(basis,eqs):
    for w in eqs:
        while w>1:
            p=w.bit_length()-1
            if p not in basis:
                basis[p]=w
                break
            w ^= basis[p]
        if w==1:
            return False
    return True
base={}
assert extend(base,(rectangle(i,j,pencil[i],pencil[j]) for i,j in combinations(V,2)))
def orbit_eq(A,offset):
    return ([rectangle(i,offset+j,S,T) for i,S in enumerate(pencil) for j,T in enumerate(A)]
            + [rectangle(offset+i,offset+j,A[i],A[j]) for i,j in combinations(range(3),2)])
rb=[]
for A in R:
    b=base.copy()
    rb.append(b if extend(b,orbit_eq(A,16)) else None)
ce=[orbit_eq(B,19) for B in C]
def cell_union(A):
    return frozenset(e for F in A for e in F if edges[e][1]<9)
rc,cc=list(map(cell_union,R)),list(map(cell_union,C))
assert all(len(D)==18 for D in rc+cc)

count=Counter()
direction_hist=Counter()
quarter=[]
for i,A in enumerate(R):
    for j,B in enumerate(C):
        if rc[i]!=cc[j]:
            continue
        count["equal direction sets"]+=1
        if not intersections(A,B):
            continue
        count["all intersections two"]+=1
        invariant = {move(F,H) for F in A+B} == set(A+B)
        count["quarter-invariant unsigned"]+=int(invariant)
        if rb[i] is None:
            continue
        b=rb[i].copy()
        if not extend(b,ce[j]):
            continue
        if not extend(b,(rectangle(16+l,19+m,S,T)
                         for l,S in enumerate(A) for m,T in enumerate(B))):
            continue
        count["all rectangles signable"]+=1
        dirs=set()
        for e in rc[i]:
            a,c=edges[e]
            dx,dy=(c//3-a//3)%3,(c%3-a%3)%3
            dirs.add(min((dx,dy),((-dx)%3,(-dy)%3)))
        direction_hist[tuple(sorted(dirs))]+=1
        if invariant:
            quarter.append(i)
print("stabilizer edge orbits, degree-correct seeds per side:",len(orbs),len(seeds))
print("internally intersection-correct / also signable per side:",len(R),sum(b is not None for b in rb))
print("labelled seed-pair counts:",dict(count))
print("signable pairs by direction classes:",dict(sorted(direction_hist.items())))
print("quarter-invariant signable pairs:",len(quarter))
for i in quarter:
    print("quarter row seed (lexicographic K16 edge indices):",sorted(R[i][0]))
```
