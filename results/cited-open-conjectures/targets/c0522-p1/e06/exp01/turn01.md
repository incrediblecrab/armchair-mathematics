```python
from itertools import combinations, combinations_with_replacement
from collections import Counter

# Root: a=0, b=1, u=2, B={3,...,9}; u misses 9. By symmetry y=10.
a,b,u,y = 0,1,2,10
B = set(range(3,10))
root = {(v,w) for v in (a,b,u) for w in B if (v,w)!=(u,9)}
def pair(i,j):
    return tuple(sorted((i,j)))

# If b is in the witness, check the twin swap on every matching using ay.
def pm(V):
    if not V:
        yield frozenset()
        return
    i,*R = V
    for j in R:
        for rest in pm([k for k in R if k!=j]):
            yield rest | {pair(i,j)}
swaps = 0
for rest in pm([b,11,12,13,14,15,16,17]):
    M = rest | {pair(a,y)}
    tr = {a:b,b:a}
    N = {pair(tr.get(i,i),tr.get(j,j)) for i,j in M}
    assert pair(a,y) not in N and len(set().union(*N))==10
    swaps += 1
print("matchings using ay with b present, all escaped by twin swap:",swaps)

# After removing a Tutte barrier, adding ay restores a perfect matching.
# Thus there are exactly t+2 odd components, two containing the endpoints.
# Every vertex in any other component is a common H-neighbor of a,y.
# Enumerate all such shapes with <=2 other-component vertices, including
# even components. Barrier vertices have no forced cross edges.
def shapes():
    for t in range(5):
        for i in range(1,11,2):
            for j in range(1,11,2):
                for others in [(),(1,),(2,),(1,1)]:
                    if t+i+j+sum(others)==10 and sum(k%2 for k in others)==t:
                        yield t,i,j,others

# Orbits of placements inside blocks: colors u, ordinary B, exceptional B,
# ordinary outsider. a,y have fixed blocks; b is absent by the swap.
classes = [[u],list(range(3,9)),[9],list(range(11,22))]
def placements(sizes, used=(0,0,0,0)):
    if not sizes:
        yield []
        return
    for colors in combinations_with_replacement(range(4), sizes[0]):
        ends = tuple(used[i]+colors.count(i) for i in range(4))
        if any(ends[i]>len(classes[i]) for i in range(4)):
            continue
        block = [v for i in range(4) for v in classes[i][used[i]:ends[i]]]
        for tail in placements(sizes[1:],ends):
            yield [block]+tail

checked=Counter()
stages=Counter()
survive=Counter()
for t,i,j,others in shapes():
    for bar,aa,yy,*extra in placements((t,i-1,j-1,*others)):
        key=(t,i,j,others)
        checked[key]+=1
        comps=[[a]+aa,[y]+yy]+extra
        F=root.copy()
        for X,Y in combinations(comps,2):
            F.update(pair(v,w) for v in X for w in Y if {v,w}!={a,y})
        if pair(u,9) in F:
            continue
        h=[set() for _ in range(22)]
        for v,w in F:
            h[v].add(w); h[w].add(v)
        if max(map(len,h))>7 or len(h[y]&B)>2:
            continue
        stages[key]+=1
        # A K3,7 separates two odd sides in the corresponding G ten-set.
        if any(len(h[v]&h[w]&h[z])>=7 for v,w,z in combinations(range(22),3)):
            continue
        survive[key]+=1
        assert t==0 and not extra and (i,j) in ((3,7),(5,5))
        if i==3:
            assert all(v not in B and len(h[v]&B)==6 and h[v]-B=={y} for v in aa)
        else:
            assert u in aa and y in h[u] and len(h[u]-B)==1

print("shape: canonical placements / degree+light+root-compatible / K3,7-free")
for key,n in sorted(checked.items()):
    print(key,n,stages[key],survive[key])
assert {(t,i,j) for (t,i,j,_),n in survive.items() if n}=={(0,3,7),(0,5,5)}
# Assign each light y one witness. Each 3+7 consumes two distinct
# nonlight rows, each usable for only one y; each 5+5 uses u's sole slot.
budgets=Counter()
for q in range(2):
    for m in range(14):
        rest=13-q-3*m
        if rest>=0:
            budgets[12*m+3*rest]+=1
slots=7*(7-2)
print("outsider incidence lower bounds (bound: number of (m,q)):",sorted(budgets.items()))
print("minimum required:",min(budgets),"available:",slots,"feasible profiles:",sum(n for v,n in budgets.items() if v<=slots))
```
