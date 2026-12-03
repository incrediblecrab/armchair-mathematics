```python
from itertools import combinations
from math import comb
import networkx as nx

def peel(B):
    D = set(B)
    sizes = []
    for axis in (0, 1, 0):
        best = {}
        for i,j in D:
            k,v = (i,j) if axis == 0 else (j,-i)
            best[k] = min(best.get(k,v),v)
        gone = {(k,v) if axis == 0 else (-v,k) for k,v in best.items()}
        sizes.append(len(gone))
        D -= gone
    return sizes,D

def audit(n,B):
    V = range(1,n+1)
    sizes,D = peel(B)
    W = {(b,j) for b,c,d,e,j in combinations(V,5)
         if {(b,j),(b,e),(c,e),(c,d)} <= B}
    # Ordinary peeling retains a subset of the witnessed cells, not every one.
    assert D <= W
    paths = sum({(a,f),(b,f),(b,e),(c,e),(c,d)} <= B
                for a,b,c,d,e,f in combinations(V,6))
    assert bool(paths) == any((a,j) in B for b,j in W for a in range(1,b))
    assert all(x<=n-i-1 for i,x in enumerate(sizes))
    if not paths:
        assert len({j for b,j in W}) == len(W)
        assert all(j>=5 and all((a,j) not in B for a in range(1,b)) for b,j in W)
    return sizes,D,W,paths

E6 = tuple(combinations(range(1,7),2))
strict = missed = pathfree = 0
for mask in range(1<<15):
    B = {e for h,e in enumerate(E6) if mask>>h&1}
    _,D,W,paths = audit(6,B)
    strict += D != W
    missed += bool(paths) and not any((a,j) in B for b,j in D for a in range(1,b))
    pathfree += not paths
print("32768 masks: strict D subset W",strict,"paths missed by D",missed,
      "path-free",pathfree,flush=True)
B12 = {e for h,e in enumerate(combinations(range(1,13),2))
       if not (0x55295ebbc1a0570>>h&1)}
B24 = B12 | {(i+12,j+12) for i,j in B12}
sizes,D,W,paths = audit(24,B24)
V = range(1,25)
red = lambda q: all(e not in B24 for e in combinations(q,2))
print("24-witness: blue edges",len(B24),"red K5",sum(map(red,combinations(V,5))),
      "blue AP6",paths,"passes",sizes,"D",sorted(D),"W",sorted(W),flush=True)
for k in (3,4):
    t = min(q[-1] for q in combinations(V,k) if red(q))
    H = sorted(j for b,j in D if b>t)
    assert all((i,j) not in B24 for i in range(1,t+1) for j in H)
    assert (len(H)<=5 and all(e in B24 for e in combinations(H,2))) if k==3 else not H
    print("first completed red clique",k,"cut",t,"H",H,flush=True)

# Lower blue-edge bounds for an avoider; stop a row only after excluding
# every integer edge count up to the four-pass upper bound.
def cap(n):
    return min(comb(n,2),4*n-10) if n>=5 else comb(n,2)

atlas = [[] for _ in range(8)]
for idx,g in enumerate(nx.graph_atlas_g()):
    d = len(g)
    adj = tuple(sum(1<<j for j in g[i]) for i in range(d))
    cl = []
    for s in range(1,1<<d):
        vs = tuple(i for i in range(d) if s>>i&1)
        if len(vs)>=5 and all(not (adj[i]&s) for i in vs):
            break
        if all((adj[i]&s).bit_count()==len(vs)-1 for i in vs):
            common = (1<<d)-1
            for i in vs:
                common &= adj[i]
            cl.append((vs,common.bit_count()))
    else:
        atlas[d].append((idx,g.number_of_edges(),tuple(x.bit_count() for x in adj),cl))

L = {1:[0], 2:[comb(n,2) for n in range(6)]}
def profile(k,n,m):
    delta = min(n-1,m-L[k][n-1])
    if n*delta<2*m:
        return
    for d in range(2*m//n+1):
        r = n-1-d
        if r>=len(L[k-1]) or d>delta:
            continue
        assert d<=7
        for idx,h,deg,cl in atlas[d]:
            inside = comb(d,2)-h
            rem = m-d-inside
            xmin = deg
            xmax = tuple(min(r,delta-d+z) for z in deg)
            if any(a>b for a,b in zip(xmin,xmax)):
                continue
            lo = max(sum(xmin),rem-cap(r),2*rem-r*delta)
            hi = min(sum(xmax),rem-L[k-1][r],2*rem-r*d)
            if lo>hi or any(len(c)>=k for c,_ in cl):
                continue
            req = []
            for c,common in cl:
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

for k in (3,4,5):
    L[k]=[0]
    for n in range(1,26):
        start=L[k][-1]
        if n>2:
            start=max(start,(n*start+n-3)//(n-2))
        if k==3 and n>10:
            # Independence number <=5 excludes bipartiteness. Outside a
            # shortest odd cycle each vertex has <=2 neighbours on it.
            redmax=max(g+2*(n-g)+(n-g)**2//4 for g in range(5,n+1,2))
            start=max(start,comb(n,2)-redmax)
            if n==12:
                # 30 red edges would imply 5-regularity, hence 5g<=2n.
                start=max(start,37)
        for m in range(start,cap(n)+1):
            p=profile(k,n,m)
            if p is not None:
                L[k].append(m)
                if (k,n) in ((3,12),(4,18),(4,19),(5,25)):
                    print("first relaxed profile",k,n,m,p,flush=True)
                break
        else:
            print("excluded by integer bounds: k,n =",k,n,flush=True)
            break
    print("lower bounds",k,L[k],flush=True)
print("87-edge prerequisite established by this relaxation:",
      len(L[5])<=25 or L[5][25]>=87)
```
