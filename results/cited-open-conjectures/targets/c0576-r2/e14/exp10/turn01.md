```python
from itertools import combinations
from collections import Counter

# a+5*b denotes a+b*theta, and 25 denotes infinity.
T = frozenset([25,0,1,2,3,4])
def add(x,y):
    return (x%5+y%5)%5 + 5*((x//5+y//5)%5)
def mul(x,y):
    a,b,c,d=x%5,x//5,y%5,y//5
    return (a*c+2*b*d)%5 + 5*((a*d+b*c)%5)
inv={x: next(y for y in range(1,25) if mul(x,y)==1) for x in range(1,25)}
gen=[[add(x,t) for x in range(25)]+[25] for t in (1,5)]
gen += [[mul(x,t) for x in range(25)]+[25] for t in range(1,25)]
gen += [[25]+[inv[x] for x in range(1,25)]+[0]]
planes={T}
todo=[T]
while todo:
    H=todo.pop()
    for g in gen:
        J=frozenset(g[x] for x in H)
        if J not in planes:
            planes.add(J)
            todo.append(J)
triples=Counter(t for H in planes for t in combinations(sorted(H),3))
assert len(triples)==2600 and set(triples.values())=={1}
K=frozenset((5,20))
X=frozenset((6,21))
def matching(Y):
    return tuple(sorted(tuple(sorted(H&T)) for H in planes if Y<=H and len(H&T)==2))
mk,mx=matching(K),matching(X)
ext=sorted(set(range(26))-T)
alts=[frozenset(Y) for Y in combinations(ext,2) if matching(frozenset(Y))==mx]
print("planes",len(planes),"by central intersection",sorted(Counter(len(H&T) for H in planes).items()))
print("matchings",mk,mx,"same-matching X choices",sorted(tuple(sorted(Y)) for Y in alts))
for Y in alts:
    print(tuple(sorted(Y)),"points shared with K",len(Y&K),"planes shared with K",sum(Y|K<=H for H in planes))
print("exterior line matching-size distribution",sorted(Counter(len(matching(frozenset(Y))) for Y in combinations(ext,2)).items()))
``` 

