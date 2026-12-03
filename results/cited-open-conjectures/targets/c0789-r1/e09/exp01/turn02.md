```python
from itertools import combinations
from collections import Counter

V = range(16)
E = list(combinations(V, 2))
idx = {e:i for i,e in enumerate(E)}
def edge(a,b):
    return idx[tuple(sorted((a,b)))]
def tr(a,b):
    return ([3*((x+a)%3)+(y+b)%3 for x in range(3) for y in range(3)]
            + [9+(x+a)%3 for x in range(3)] + [12+(y+b)%3 for y in range(3)] + [15])
Q = ([3*((-y)%3)+x for x in range(3) for y in range(3)]
     + [12+x for x in range(3)] + [9+(-y)%3 for y in range(3)] + [15])
def ep(p):
    return [edge(p[a],p[b]) for a,b in E]
def move(F,p):
    return frozenset(p[i] for i in F)
H = ep(Q)
T = [ep(tr(a,b)) for a in range(3) for b in range(3)]
def orbit(F,perms):
    return tuple(dict.fromkeys(move(F,p) for p in perms))
def good(B):
    return all(len(F&G)==2 for F,G in combinations(B,2))
def cross(A,B):
    return all(len(F&G)==2 for F in A for G in B)

R = [
    [0,1,15,44,51,56,63,67,71,82,88,96,99,100,109,113],
    [0,1,15,44,52,56,61,67,72,81,90,95,99,100,109,113],
    [12,13,25,27,38,39,45,46,55,57,65,66,99,100,109,113]
]
short = []
for r in R:
    A = orbit(frozenset(r),T)
    B = A + tuple(move(F,H) for F in A)
    assert len(set(B))==6 and good(B) and {move(F,H) for F in B}==set(B)
    short.append(B)

# The 9-orbit seed has neighbors R0,C0 at u. Q fixes cell 00;
# its two neighbors are fixed by Q^2, which fixes only 00,u,R0,C0.
fixed = frozenset(edge(a,b) for a,b in [(15,9),(15,12),(0,9),(0,12)])
rest = set(V)-{0,9,12,15}
todo = {edge(a,b) for a,b in combinations(sorted(rest),2)}
orbs = []
while todo:
    i = min(todo)
    O = {i}
    j = H[i]
    while j not in O:
        O.add(j)
        j = H[j]
    orbs.append(frozenset(O))
    todo -= O
def degree(F):
    return sum((1 << (5*a)) + (1 << (5*b)) for a,b in (E[i] for i in F))
target = sum(2 << (5*a) for a in rest)
deg = list(map(degree,orbs))
sizes = list(map(len,orbs))
seeds = []
for n in range(3,7):
    for c in combinations(range(len(orbs)),n):
        if sum(sizes[i] for i in c)==12 and sum(deg[i] for i in c)==target:
            seeds.append(fixed.union(*(orbs[i] for i in c)))
assert all(move(F,H)==F for F in seeds)
nine = []
for F in seeds:
    B = orbit(F,T)
    assert len(B)==9
    if good(B):
        nine.append(B)

pencil = [frozenset([120]+[i for i,e in enumerate(E) if a in e]) for a in V]
def signable(B):
    blocks = pencil + list(B)
    piv = {}
    for j,S in enumerate(blocks):
        for i in range(j):
            a,b = S & blocks[i]
            w = (1 | (1<<(1+121*i+a)) | (1<<(1+121*i+b))
                 | (1<<(1+121*j+a)) | (1<<(1+121*j+b)))
            while w>1:
                k = w.bit_length()-1
                if k not in piv:
                    piv[k] = w
                    break
                w ^= piv[k]
            if w==1:
                return False
    return True

print("Q edge-orbit lengths on residual 12 vertices:",sorted(Counter(sizes).items()))
print("9-orbit seeds: degree-correct, internal intersections, internal rectangles:",
      len(seeds),len(nine),sum(signable(B) for B in nine))
for i,A in enumerate(short,1):
    pairs = [B for B in nine if cross(A,B)]
    viable = [B for B in pairs if signable(A+B)]
    print("short case",i,"joint intersections / joint rectangles:",len(pairs),len(viable))
    for B in viable:
        print("  9-orbit seed:",sorted(B[0]))
```
