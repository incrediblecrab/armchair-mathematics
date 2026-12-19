```python
from itertools import combinations
from math import comb
from functools import lru_cache
import networkx as nx

def peel(B):
    D = set(B)
    sizes = []
    for axis in (0, 1, 0):
        chosen = {}
        for i, j in D:
            key, val = (i, j) if axis == 0 else (j, -i)
            chosen[key] = min(chosen.get(key, val), val)
        gone = {(a, z) if axis == 0 else (-z, a) for a, z in chosen.items()}
        D -= gone
        sizes.append(len(gone))
    return sizes, D

def audit(n, B):
    V = range(1, n + 1)
    sizes, D = peel(B)
    direct = {(b,j) for b,c,d,e,j in combinations(V,5)
              if {(b,j),(b,e),(c,e),(c,d)} <= B}
    assert D == direct
    paths = sum({(a,f),(b,f),(b,e),(c,e),(c,d)} <= B
                for a,b,c,d,e,f in combinations(V,6))
    assert bool(paths) == any((a,j) in B for b,j in D for a in range(1,b))
    return sizes, D, paths

V6 = list(combinations(range(1,7),2))
for mask in range(1 << 15):
    audit(6, {e for h,e in enumerate(V6) if mask >> h & 1})
red12 = 0x55295ebbc1a0570
B12 = {e for h,e in enumerate(combinations(range(1,13),2)) if not (red12 >> h & 1)}
B24 = B12 | {(i+12,j+12) for i,j in B12}
sizes,D,paths = audit(24,B24)
red5 = sum(all(e not in B24 for e in combinations(q,2))
           for q in combinations(range(1,25),5))
print("peeling verified on 32768 six-vertex masks; 24-witness:",
      "blue edges",len(B24),"red K5",red5,"blue AP6",paths,
      "passes",sizes,"survivors",sorted(D),flush=True)

# Integer relaxation around a minimum-blue-degree vertex v.
# G is the RED graph on its d blue neighbours. R is the remaining r vertices.
# x[i] counts blue edges from i in G to R.
atlas = [[] for _ in range(8)]
for idx,g in enumerate(nx.graph_atlas_g()):
    d = len(g)
    adj = tuple(sum(1<<j for j in g[i]) for i in range(d))
    redcl, blueomega = [], 0
    for s in range(1,1<<d):
        vs = tuple(i for i in range(d) if s>>i&1)
        if all(not (adj[i]&s) for i in vs):
            blueomega = max(blueomega,len(vs))
        if all((adj[i]&s).bit_count()==len(vs)-1 for i in vs):
            common = (1<<d)-1
            for i in vs:
                common &= adj[i]
            redcl.append((vs,common.bit_count()))
    if blueomega <= 4:  # v together with five blue-complete neighbours is forbidden
        atlas[d].append((idx,g.number_of_edges(),tuple(x.bit_count() for x in adj),redcl))

def cap(n):
    return min(comb(n,2),4*n-10) if n>=5 else comb(n,2)

L = {1:[0], 2:[comb(n,2) for n in range(6)]}

def first_profile(k,n,m):
    delta_max = m-L[k][n-1]  # delete a maximum-degree vertex
    if n*delta_max < 2*m:
        return
    for d in range(2*m//n+1):
        r = n-1-d
        if r>=len(L[k-1]) or d>delta_max:
            continue
        assert d<=7
        for idx,h,deg,cliques in atlas[d]:
            inside = comb(d,2)-h
            rem = m-d-inside  # e_B(R)+sum x
            xmin = deg  # degree >=d at every vertex of G
            xmax = tuple(min(r,delta_max-d+z) for z in deg)
            if any(a>b for a,b in zip(xmin,xmax)):
                continue
            lo = max(sum(xmin), rem-cap(r), 2*rem-r*delta_max)
            hi = min(sum(xmax), rem-L[k-1][r], 2*rem-r*d)
            if lo>hi or any(len(c)>=k for c,_ in cliques):
                continue
            req = []
            for c,common in cliques:
                # The common red neighbours of c, INCLUDING the 'common'
                # vertices inside G, avoid red K_(k-|c|).
                need = r+common-(len(L[k-len(c)])-1)
                if need>sum(xmin[i] for i in c):
                    req.append((c,need))
            if any(need>sum(xmax[i] for i in c) for c,need in req):
                continue
            x = list(xmin)
            def dfs(i,total):
                if total+sum(xmin[i:])>hi or total+sum(xmax[i:])<lo:
                    return
                if any(sum(x[j] if j<i else xmax[j] for j in c)<need for c,need in req):
                    return
                if i==d:
                    return tuple(x)
                for z in range(xmin[i],min(xmax[i],hi-total-sum(xmin[i+1:]))+1):
                    x[i]=z
                    ans=dfs(i+1,total+z)
                    if ans is not None:
                        return ans
            ans=dfs(0,0)
            if ans is not None:
                return d,r,idx,ans,rem-sum(ans)

for k,limit in ((3,25),(4,25),(5,25)):
    L[k]=[0]
    for n in range(1,limit+1):
        start=L[k][-1]
        if n>2:
            start=max(start,(n*start+n-3)//(n-2))
        if k==3 and n>10:
            # A triangle-free red graph here is nonbipartite (alpha<=5).
            # A shortest odd cycle has g>=5; an outside vertex has <=2
            # neighbours on it. The remaining graph is triangle-free.
            redmax=max(g+2*(n-g)+(n-g)**2//4 for g in range(5,n+1,2))
            start=max(start,comb(n,2)-redmax)
            if n==12:
                # 30 red edges would make the red graph 5-regular.
                # Summing degrees on the shortest odd cycle gives 5g<=2n.
                start=max(start,37)
        for m in range(start,cap(n)+1):
            p=first_profile(k,n,m)
            if p is not None:
                L[k].append(m)
                if (k,n) in ((3,12),(4,18),(4,19),(5,25)):
                    print("first relaxed profile",k,n,m,p,flush=True)
                break
        else:
            print("excluded by integer bounds: k,n =",k,n,flush=True)
            break
    print("blue lower bounds k =",k, L[k],flush=True)
print("87-edge prerequisite independently verified:",
      len(L[5])<=25 or L[5][25]>=87)
```
