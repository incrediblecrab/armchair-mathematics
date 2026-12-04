```python
from itertools import combinations, permutations, product
from collections import Counter

# H={0,1,2,3}; exterior point q means 4+q. Crossing planes are
# e union (4+f), with the two edges e,f having the same XOR direction.
E=list(combinations(range(4),2))
F=[[f for f in E if f[0]^f[1]==e[0]^e[1]] for e in E]
K=list(product(range(3),repeat=2))
K=[s for s in K if sum(s)<=2]
actions=[]
for pi in permutations(range(4)):
    for t in range(4):
        rows=[]
        for i,e in enumerate(E):
            j=E.index(tuple(sorted(pi[u] for u in e)))
            flip=F[j].index(tuple(sorted(pi[v]^t for v in F[i][0])))
            rows.append((j,flip))
        actions.append(rows)
def image(s,act):
    out=[None]*6
    for v,(j,f) in zip(s,act):
        out[j]=v[::-1] if f else v
    return tuple(out)
def possible(s):
    def k(i,q):
        return next(v for v,f in zip(s[i],F[i]) if q in f)
    trans=[(p,q) for p in range(4) for q in range(4)
           if all(k(i,q)==2 for i,e in enumerate(E) if p in e)]
    outer=[f for f in E if all(s[i][F[i].index(f)]==2
                               for i in range(6) if f in F[i])]
    # At most one exterior edge can have height 2, since c_(4+H)<=2.
    return trans,outer
seen=set()
hist=Counter()
nh=Counter()
relaxed=set()
for s in product(K,repeat=6):
    if s in seen: continue
    orbit={image(s,a) for a in actions}
    seen.update(orbit)
    trans,outer=possible(s)
    hist[len(trans),len(outer)]+=1
    nh[sum(2 in v for v in s)]+=1
    # Forget residual ones for a lower-bound search, not a nefness certificate.
    t=tuple(tuple(v if v==2 else 0 for v in row) for row in s)
    relaxed.add(min(image(t,a) for a in actions))
print("group size, labeled patterns, residual orbits:",len(actions),len(seen),sum(hist.values()))
print("orbits by number of excited inner edges:",sorted(nh.items()))
print("orbits by (#possible transverse twos,#possible exterior-edge twos):",sorted(hist.items()))
print("orbits after forgetting residual ones:",len(relaxed))
print("marked branches before further interval cuts:",sum(n*(2**u)*(1+v) for (u,v),n in hist.items()))
```
