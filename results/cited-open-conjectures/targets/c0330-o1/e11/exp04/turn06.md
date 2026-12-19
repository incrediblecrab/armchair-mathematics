```python
from collections import Counter
from itertools import combinations
from math import comb, prod

# Robustness check for the same rank test: bound the placement kernels
# even if EVERY (s+2)-clique of G+e is available and all rows for mark e
# are pooled. Count these cliques without enumerating target placements.
def check(k, m):
    h = k-1
    q = m-h
    n = max(k*q, m+4)
    s = n-m
    C = frozenset(range(q))
    L = [tuple(range(q+i*h, q+(i+1)*h)) for i in range(q)]
    E = {(i,v) for i in C for v in L[i]}
    pad = n-k*q
    size = m-2

    # For an outside set T, count (|T|, F-edges disjoint from T,
    # star centers NOT in T). Only states with <=1 live edge matter.
    local = Counter()
    for mask in range(1<<k):
        center_in = mask & 1
        live = 0 if center_in else h-(mask>>1).bit_count()
        if live <= 1:
            local[mask.bit_count(),live,1-center_in] += 1
    dp = Counter({(j,0,0):comb(pad,j) for j in range(pad+1)})
    for _ in C:
        nxt = Counter()
        for (t,e,c),a in dp.items():
            for (u,f,d),b in local.items():
                if t+u<=size and e+f<=1:
                    nxt[t+u,e+f,c+d] += a*b
        dp = nxt
    profile = {(e,c):v for (t,e,c),v in dp.items() if t==size}
    assert profile == {(0,0):comb(n-q,k-3), (1,1):len(E)}

    # Explicit separating T for each mark. The exact profile shows that
    # these exhaust ALL newly formed cliques, so there is no second
    # nonzero evaluation row for the same mark, even across placements.
    new = set()
    for mark in E:
        u,v = mark
        T = (C-{u}) | (set(L[u])-{v})
        assert len(T)==size and {e for e in E if T.isdisjoint(e)}=={mark}
        new.add(T)
    assert len(new)==len(E)

    # Every old row has all q centers in T; it factors through the
    # (k-1)-dimensional quotient by the center vectors. To attain that
    # rank, use actual placement kernels, not arbitrary old cliques.
    B = tuple(range(m))
    assert set(B)==C|set(L[0])
    x = [2*i*i+3*i+1 for i in range(n)]  # distinct non-affine relabeling
    def val(T,a,b):
        return (x[b]-x[a])*prod((x[a]-x[z])*(x[b]-x[z]) for z in T)
    pivots = set()
    for a,b in combinations(L[0],2):
        mark = (0,a)
        O = C-{0}
        path = [0,a,b]+[v for v in L[0] if v not in (a,b)]
        live = {e for e in E-{mark} if O.isdisjoint(e)}
        assert all(set(e)<=set(path) for e in live)
        assert all((min(i,j),max(i,j)) not in live for i,j in zip(path,path[1:]))
        outside = (O|set(path))-{a,b}
        assert outside == set(B)-{a,b} and val(outside,*mark)==0
        # All other basis entries vanish by repeated Vandermonde labels.
        assert val(outside,a,b)!=0
        pivots.add((a,b))
    r = len(pivots)
    assert r==comb(h,2)
    D = len(E)
    invisible = comb(m,2)-D-r
    assert invisible==comb(q,2)
    if k==3:
        sat=m//2
    elif k==4:
        sat=m//2 if m%2==0 else (m+3)//2
    elif k==5:
        sat=(5*m+1)//6
    else:
        ak=3*2**(k//2-1)-2 if k%2==0 else 2**((k+1)//2)-2
        assert m>=ak
        sat=m-m//ak
    print((s,k,m), "pad",pad,"old_cliques",profile[0,0],
          "new_cliques=D",D,"r",r,"unseen_dimensions",invisible,
          "path_sat",sat,"edge_surplus_vs_conjecture",comb(m,2)-D-sat,flush=True)

for k,m in [(3,4),(3,6),(4,5),(5,7),(6,10),(6,12),(7,17),(8,23),(9,30),(10,46)]:
    check(k,m)
```
