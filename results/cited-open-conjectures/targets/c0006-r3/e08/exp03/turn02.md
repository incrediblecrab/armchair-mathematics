```python
from itertools import permutations, product, combinations
from collections import Counter

perms = list(permutations(range(5)))
def blue(x,y):
    return (x-y)%5 in (0,1,4)
def canon(p):
    return min(tuple(s*(x-p[0])%5 for x in p) for s in (-1,1))
first = sorted(set(map(canon,perms)))
orders = list(product(first,perms))

# Remove an outside vertex from a proposed AP on a whole 2t-clique
# plus that vertex. Test exactly its required neighbours in the clique.
# A dummy middle of total width 10 makes the outer two layers disjoint
# from the median. Accept only if every required neighbour is known
# in the opposite outer layer (hence independent of the interior).
def insertion(A,B,h,v):
    t = h+v+10
    for i in range(5):
        e = (i,(i+1)%5)
        front = [x for x in A if x in e for _ in range(h)]
        back = [x for x in B if x in e for _ in range(v)][::-1]
        for j,x in enumerate(A):
            if x in e:
                continue
            s = h*sum(y in e for y in A[:j])
            if s >= h+v: # not guaranteed to be strictly before median
                continue
            ids = [0] if not s else [s-1,s]
            if all(a<len(back) and blue(x,back[a]) for a in ids):
                return (e,"low",x,s)
        for j,x in enumerate(B):
            if x in e:
                continue
            q = v*sum(y in e for y in B[j+1:])
            if q >= h+v:
                continue
            if all(a<len(front) and blue(x,front[a]) for a in (q,q+1)):
                return (e,"high",x,q)
    return None

# At outer widths 2 and 1, three pairs must use three different
# high runs and at least two low runs. Inflating one pair in each
# of two distinct low runs by v-1 gives 2v+1 pairs at (v+1,v).
def shell3(A,B):
    ok = set()
    for lo in set(combinations(tuple(x for x in A for _ in range(2)),3)):
        for hi in combinations(B[::-1],3):
            if all(blue(x,y) for x,y in zip(lo,hi)) and all(blue(x,y) for x,y in zip(hi,lo[1:])):
                ok.update(c for c in range(5) if blue(hi[-1],c))
    return frozenset(ok)

shells = {p:shell3(*p) for p in orders}
for h,v in [(1,2),(2,3),(4,7),(3,1),(4,2),(7,4),(2,1),(3,2),(4,3),(5,4)]:
    hist=Counter()
    misses=[]
    for A,B in orders:
        if insertion(A,B,h,v) is not None:
            hist["whole clique + 1"]+=1
        elif h==v+1 and len(shells[A,B])==5:
            hist["extensible shell"]+=1
        else:
            hist["unresolved"]+=1
            misses.append((A,B,sorted(set(range(5))-shells[A,B])))
    print((h,v),dict(hist),"first 4 unresolved:",misses[:4],flush=True)

# For unit-width layers, 4 shell vertices per outer layer-pair
# suffice, since each one- or two-layer core beats 2t.
s2min=5
for A,B in orders:
    ok=set()
    for lo in combinations(A,2):
        for hi in combinations(B[::-1],2):
            if blue(lo[0],hi[0]) and blue(hi[0],lo[1]) and blue(lo[1],hi[1]):
                ok.update(c for c in range(5) if blue(hi[1],c))
    s2min=min(s2min,len(ok))
print("minimum number of joinable types for two distinct shell pairs:",s2min)
```
