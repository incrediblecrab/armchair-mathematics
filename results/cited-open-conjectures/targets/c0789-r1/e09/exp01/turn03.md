```python
from itertools import combinations
from collections import Counter

V = range(16)
E = list(combinations(V, 2))
idx = {e:i for i,e in enumerate(E)}
def edge(a,b):
    return idx[tuple(sorted((a,b)))]
def ep(p):
    return [edge(p[a],p[b]) for a,b in E]
def move(F,p):
    return frozenset(p[e] for e in F)

Q = ep([3*((-y)%3)+x for x in range(3) for y in range(3)]
       + [12+x for x in range(3)] + [9+(-y)%3 for y in range(3)] + [15])
T = [ep([3*((x+a)%3)+(y+b)%3 for x in range(3) for y in range(3)]
        + [9+(x+a)%3 for x in range(3)] + [12+(y+b)%3 for y in range(3)] + [15])
     for a in range(3) for b in range(3)]
fixed = frozenset(edge(v,w) for v,w in [(15,9),(9,0),(0,12),(12,15)])
rest = set(V)-{15,9,0,12}
todo = {edge(v,w) for v,w in combinations(sorted(rest),2)}
orbs = []
while todo:
    i = min(todo)
    O = {i,Q[i],Q[Q[i]],Q[Q[Q[i]]]}
    orbs.append(O)
    todo -= O
def degree(F):
    return sum((1 << (5*a)) + (1 << (5*b)) for a,b in (E[e] for e in F))
d = list(map(degree,orbs))
target = sum(2 << (5*v) for v in rest)
pencil = [frozenset([120]+[i for i,e in enumerate(E) if a in e]) for a in V]
def equations(blocks):
    for j,S in enumerate(blocks):
        for i in range(j):
            a,b = S & blocks[i]
            w = (1 << a) | (1 << b)
            yield 1 | (w << (1+121*i)) | (w << (1+121*j))
def ranks(blocks):
    piv = {}
    for w in equations(blocks):
        while w:
            h = w.bit_length()-1
            if h not in piv:
                piv[h] = w
                break
            w ^= piv[h]
    return len(piv)-(0 in piv),len(piv)

# Diagnose whether the rejection already has an unsigned certificate:
# any two quotient points in three distinct blocks contradict lambda=2.
tested = 0
for n in range(3,7):
    for c in combinations(range(len(orbs)),n):
        if sum(d[i] for i in c)!=target:
            continue
        F = fixed.union(*(orbs[i] for i in c))
        B = [move(F,t) for t in T]
        if not all(len(S&G)==2 for S,G in combinations(B,2)):
            continue
        tested += 1
        blocks = pencil+B
        mult = Counter(p for S in blocks for p in combinations(sorted(S),2))
        bad = sorted(p for p,m in mult.items() if m>2)
        print("seed",sorted(F),"rectangle ranks",ranks(blocks),
              "point pairs in >2 blocks",len(bad))
        if bad:
            p = bad[0]
            print("  point pair",p,"in blocks",
                  [i for i,S in enumerate(blocks) if all(e in S for e in p)])
        else:
            for size in range(2,10):
                # Translate any obstructing subset to contain factor T[0](F).
                witness = None
                for tail in combinations(range(1,9),size-1):
                    sub = (0,)+tail
                    r,ra = ranks(pencil+[B[i] for i in sub])
                    if r<ra:
                        witness = (sub,r,ra)
                        break
                if witness:
                    print("  minimum inconsistent factor subset and ranks:",witness)
                    break
assert tested==6
```
