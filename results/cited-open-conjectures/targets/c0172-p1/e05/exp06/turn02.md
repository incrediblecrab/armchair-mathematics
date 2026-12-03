```python
from itertools import product, combinations_with_replacement, combinations
from functools import lru_cache
from collections import Counter

base = [tuple(map(int,s)) for s in "016 024 046 146 248 357 358 578".split()]
fills = [(2,0),(3,0),(3,1)]

def polygon_check(P):
    S = set(P)
    pos = {v:i for i,v in enumerate(P)}
    def allowed(u,v):
        return u not in S or v not in S or abs(pos[u]-pos[v]) == 1
    @lru_cache(None)
    def triang(poly):
        if len(poly) == 2:
            return (frozenset(),)
        a,b = poly[0],poly[-1]
        if not allowed(a,b):
            return ()
        return tuple(L | R | {tuple(sorted((a,poly[i],b)))}
                     for i in range(1,len(poly)-1)
                     if allowed(a,poly[i]) and allowed(poly[i],b)
                     for L in triang(poly[:i+1]) for R in triang(poly[i:]))
    actual = triang((*P,7,1))
    bytip = {}
    for fs in actual:
        ((j,),) = [tuple(set(f)-{1,7}) for f in fs if {1,7} <= set(f)]
        assert j not in bytip
        bytip[j] = fs
    assert set(bytip) == S
    return bytip

def half(P,polygons,spec,reverse,front,back):
    j,t = spec
    h,l = (back,front) if reverse else (front,back)
    c = dict.fromkeys((*P,2,5,6),0)
    c.update({1:h,4:l,8:h,7:l})
    m,r = fills[t]
    a,x,b,y = (4,8,7,1) if r else (1,4,8,7)
    path = (x,*range(20,19+m),y)
    assert c[a] == c[b] and c[x] == c[y] and c[a] != c[x]
    c.update(zip(path[1:-1],sorted({0,1,2,3}-{h,l})))
    faces = base + list(polygons[P[j]])
    for idx,(pole,(u,v)) in enumerate(product((a,b),zip(path,path[1:]))):
        g = 22+idx
        assert len({c[pole],c[u],c[v]}) == 3
        c[g] = 6-c[pole]-c[u]-c[v]
        faces.extend([(pole,u,g),(u,v,g),(v,pole,g)])
    return faces,c

def check(k):
    P = (0,*range(9,9+k),3)
    polygons = polygon_check(P)
    count = needs_repair = 0
    sample = None
    for A,B in combinations_with_replacement(product(range(k+2),range(3)),2):
        for rev in (False,True):
            tips = (A[0],k+1-B[0] if rev else B[0])
            first = int(tips[1] < tips[0])
            adj,col,edgefreq = {},{},Counter()
            for s,(spec,r) in enumerate(((A,False),(B,rev))):
                front,back = (1,2) if s == first else (3,1)
                fs,c = half(P,polygons,spec,r,front,back)
                loc = P[::-1] if r else P
                names = {v:('P',i) for i,v in enumerate(loc)}
                names.update({v:(s,v) for v in c if v not in names})
                for v in c:
                    assert col.setdefault(names[v],c[v]) == c[v]
                for f in fs:
                    for u,v in combinations([names[v] for v in f],2):
                        adj.setdefault(u,set()).add(v)
                        adj.setdefault(v,set()).add(u)
                        edgefreq[frozenset((u,v))] += 1
            assert set(edgefreq.values()) == {1,2} and sum(v==1 for v in edgefreq.values()) == 6
            assert len(adj)-len(edgefreq)+sum(edgefreq.values())//3 == 1
            seen = {v:{col[u] for u in us} for v,us in adj.items()}
            assert all(len(seen[v]) >= min(3,len(us)) for v,us in adj.items())
            count += 1
            needs_repair += any(j not in tips for j in range(1,k+1))
            if k == 6 and not rev and A == B == (0,0):
                sample = [sorted(seen['P',i]) for i in range(k+2)]
    print(k,"triangulations",len(polygons),"full graphs certified",count,
          "pairs with an interior vertex that neither half can satisfy alone on zero word",
          needs_repair,flush=True)
    if sample:
        print("k=6 aligned j=0 even/even zero-word neighborhood palettes:",sample)
    return count

print("Total certificates:",sum(check(k) for k in range(1,7)))
w = (0,0,0,1,2,1,2,0)
print("Same graph, pinned word",w,"admissible ordered colors of the two 7s:",
      [(a,b) for a,b in product(range(4),repeat=2)
       if all(len({w[i-1],w[i+1],a,b})>=3 for i in range(1,len(w)-1))])
```
