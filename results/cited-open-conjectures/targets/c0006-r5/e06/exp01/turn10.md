```python
from itertools import product, permutations, combinations
from functools import lru_cache
from collections import Counter
from math import comb, factorial, prod

@lru_cache(None)
def compositions(n, k):
    if k == 1:
        return [(n,)]
    return [(v,)+p for v in range(n+1) for p in compositions(n-v,k-1)]

def audit():
    stats = Counter()
    ambiguous = []
    for s in range(5):
        for z in range((s+1)//2+1):
            for b,d in product(compositions(1+s-2*z,5),compositions(s,5)):
                bd = tuple(zip(b,d))
                if any(tuple(bd[(j+h*i)%5] for i in range(5)) < bd
                       for j in range(5) for h in (-1,1)):
                    continue
                u = [13-x-y for x,y in bd]
                twice = [sum(u)-2*(u[(i-2)%5]+u[(i+2)%5]) for i in range(5)]
                if any(x<2 or x%2 for x in twice):
                    continue
                a = [x//2 for x in twice]
                budget = 9-sum(x*y for x,y in zip(a,d))
                if budget<0:
                    continue
                stats[s,"profiles"] += 1
                if any(a[i]+a[(i+2)%5]>13 for i in range(5)):
                    continue
                h = [i for i in range(5) for _ in range(b[i])]+[-1]*z
                X = range(len(h))
                pairs = [(x,y) for x,y in combinations(X,2) if h[x]!=h[y] or h[x]==-1]
                for gm in range(1<<len(pairs)):  # Deliberately keep all labels of X.
                    g = [set() for x in X]
                    for k,(x,y) in enumerate(pairs):
                        if gm>>k&1:
                            g[x].add(y); g[y].add(x)
                    if any(g[x]&g[y] for x in X for y in g[x]):
                        continue
                    allowed = []
                    for i in range(5):
                        potential = [x for x in X if h[x] not in ((i-1)%5,(i+1)%5)]
                        allowed.append([set(S) for k in range(len(potential)+1)
                                        for S in combinations(potential,k)
                                        if all(y not in g[x] for x,y in combinations(S,2))])
                    rows = []
                    for x in X:
                        cap = [max((len(M) for M in A if x in M),default=0) for A in allowed]
                        bounds = [range(int(h[x]==i), a[i]+int(h[x]==i)) if cap[i] else (0,)
                                  for i in range(5)]
                        R = []
                        for n in product(*bounds):
                            dx = 13-len(g[x])-sum(n)
                            if dx<0 or dx>budget:
                                continue
                            if any(h[x]!=i and not n[(i-1)%5] and not n[(i+1)%5]
                                   and all(h[y]!=i for y in g[x]) for i in range(5)):
                                continue
                            if any(1+a[i]+a[(i+2)%5]-n[i]-n[(i+2)%5]>13 for i in range(5)):
                                continue
                            loss = [n[i]*max(0,b[i]-cap[i]+n[(i-1)%5]+n[(i+1)%5])
                                    for i in range(5)]
                            if sum(loss)+dx<=budget:
                                R.append((dx,n,loss))
                        if not R:
                            break
                        rows.append(R)
                    if len(rows)!=len(h):
                        continue
                    for selection in product(*rows):
                        stats[s,"joint rows"] += 1
                        dx = sum(v[0] for v in selection)
                        # At least p[i] missing edges between A_i and A_{i+1}.
                        # Rectangles from adjacent x,y in X are disjoint.
                        rect = [[n[i]*n[(i+1)%5] for i in range(5)] for _,n,_ in selection]
                        p = [max([r[i] for r in rect]+[rect[x][i]+rect[y][i]
                                                       for x,y in pairs if y in g[x]])
                             for i in range(5)]
                        ex = [max([0, a[i]*b[i]-sum(n[i] for _,n,_ in selection)+p[i-1]+p[i]]
                                  +[loss[i] for _,_,loss in selection]) for i in range(5)]
                        if dx+sum(ex)>budget:
                            continue
                        stats[s,"aggregate survivors"] += 1
                        if s:
                            ambiguous.append((s,b,d,gm,[v[:2] for v in selection],budget,ex))
    return stats, ambiguous

stats,ambiguous = audit()
print("labelled-X enumeration",sorted(stats.items()))
print("s>0 aggregate survivors",len(ambiguous),"first three",ambiguous[:3])

# Independent count: fix the seven smallest vertices of the 14-set. Choose
# the seven larger vertices in DECREASING order by scanning the rest once.
E={(0,1),(0,2),(0,6),(1,3),(1,4),(2,3),(2,7),(3,5),(4,5),(4,7),(5,6),(6,7)}
word="37373737373764066666255225522525"
w=tuple(map(int,word))
n=len(w)
red=[[tuple(sorted((x,y))) in E for y in w] for x in w]
def ap14():
    total=0
    by_maxleft=Counter()
    for I in combinations(range(n-7),7):
        dp=[1]+[0]*7
        for j in range(n-1,I[-1],-1):
            for k in range(6,-1,-1):
                if not red[I[k]][j] and (k==6 or not red[I[k+1]][j]):
                    dp[k+1]+=dp[k]
        by_maxleft[I[-1]]+=dp[7]
        total+=dp[7]
    return total,sorted(by_maxleft.items())
print("32-vertex word",word,"triangles",sum(red[i][j] and red[i][k] and red[j][k]
                                           for i,j,k in combinations(range(n),3)),
      "14-sets",comb(n,14),"left AP14",ap14())
for w in ("11661666","11662656","11663646","12664536","12665526"):
    print("order-space",w,factorial(33)//prod(factorial(int(v)) for v in w))
```
