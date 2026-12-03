```python
from collections import Counter
from functools import cache
from itertools import combinations

def check_injection(r, shapes):
    rho = tuple(sorted((*range(1, r+1), 2, r), reverse=True))
    L = [sum(x >= i for x in rho) for i in range(1, r+1)]
    cells = [(i,j) for i in reversed(range(r)) for j in range(L[i])]
    ix = {u:i for i,u in enumerate(cells)}
    n = len(cells)
    a, b, c = ix[1,0], ix[1,1], ix[0,0]
    G = set()
    for x,(i,j) in enumerate(cells):
        G.update((x,ix[i,k]) for k in range(j+1,L[i]))
        if i:
            G.update((x,ix[i-1,k]) for k in range(j))
            if L[i]-1-j == sum(w>j for w in L[i+1:]):
                G.add((x,ix[i-1,j]))
    H, K = G-{(b,c)}, G|{(a,c)}
    D = len(H)
    def upper(E):
        return [max([x]+[j for i,j in E if i==x]) for x in range(n)]
    mg, mk = upper(G), upper(K)
    def valid(T,m):
        return (all(m[x]<y for row in T for x,y in zip(row,row[1:]))
                and all(m[y]>=x for U,V in zip(T,T[1:]) for x,y in zip(U,V)))
    def swap(T):
        return tuple(tuple(b if x==a else a if x==b else x for x in row) for row in T)
    def loc(T):
        return {x:(i,j) for i,row in enumerate(T) for j,x in enumerate(row)}
    opts = {}
    for k in range(1,r+1):
        opts[k] = [(sum(1<<x for x in row), row) for row in combinations(range(n),k)
                   if all(mk[x]<y for x,y in zip(row,row[1:]))]
    for lam in [rho if z is None else z for z in shapes]:
        @cache
        def extend(i,used,prev):
            if i==len(lam):
                return ()
            return tuple((mask,row) for mask,row in opts[lam[i]]
                         if not mask&used and all(mk[y]>=x for x,y in zip(prev,row))
                         and (i+1==len(lam) or extend(i+1,used|mask,row)))
        def gen(i,used,T):
            if i==len(lam):
                yield T
                return
            for mask,row in extend(i,used,T[-1] if T else ()):
                yield from gen(i+1,used|mask,T+(row,))
        counts, weights = Counter(), Counter()
        for T in gen(0,0,()):
            t = loc(T)
            bad = t[a] == (t[c][0]+1,t[c][1])
            U = swap(T) if bad else T
            u = loc(U) if bad else t
            default = int(u[a][0]>u[c][0])
            tag = 1-default if bad else default
            assert valid(U,mg)
            # Explicit left inverse: the tag tells whether to swap back.
            assert (U if tag==default else swap(U)) == T
            d = sum(t[x][0]>t[y][0] for x,y in K)
            assert d == tag + sum(u[x][0]>u[y][0] for x,y in G)
            counts[bad,tag] += 1
            weights[d] += 1
        print("r,lambda",r,lam,"K-tableaux",sum(weights.values()),
              "unchanged tags 0,1", (counts[False,0], counts[False,1]),
              "swapped tags 0,1", (counts[True,0], counts[True,1]),
              "subtracted term normalized support",
              (D+1-max(weights),D+1-min(weights)) if weights else None, flush=True)
        extend.cache_clear()

check_injection(3, [None,(3,2,2,2,1,1),(2,2,1,1,1,1,1,1,1),(1,)*11])
check_injection(4, [None,(4,4,3,2,1,1,1),(3,3,3,3,2,2)])
```
