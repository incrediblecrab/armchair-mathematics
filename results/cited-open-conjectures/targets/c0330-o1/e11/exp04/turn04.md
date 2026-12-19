```python
from itertools import combinations
from functools import lru_cache
from math import comb, gcd, prod

# F = complement of a maximum matching on h vertices, disjoint from b copies of P3.
# Number the large block first, then the b star centers, then their 2b leaves.
def test(h, b):
    n, s, m = h+3*b, 2*b, h+b
    V = range(n)
    M = {(2*i,2*i+1) for i in range(h//2)}
    E = sorted((set(combinations(range(h),2))-M) |
               {(h+i,m+2*i+j) for i in range(b) for j in (0,1)})
    assert set(x for e in E for x in e)==set(V)
    edges = [0]*n
    for i,(a,c) in enumerate(E):
        edges[a] |= 1<<i
        edges[c] |= 1<<i
    def vertmask(S):
        return sum(1<<v for v in S)

    full = (1<<n)-1
    coords = tuple(combinations(range(m),2))
    @lru_cache(None)
    def val(T,e):
        a,c = e
        return (c-a)*prod((a-z)*(c-z) for z in V if T>>z&1)
    @lru_cache(None)
    def row(T):
        assert T.bit_count()==m-2
        return tuple(val(T,e) for e in coords)
    def prim(v):
        g = gcd(*v)
        return tuple(x//g for x in v) if g else tuple(v)
    def insert(B,v):
        v = prim(v)
        for i,w in sorted(B.items()):
            if v[i]:
                v = prim([w[i]*x-v[i]*y for x,y in zip(v,w)])
        p = next((i for i,x in enumerate(v) if x),None)
        if p is not None:
            B[p] = v

    marks, witnesses, kernel_rows, pair_shapes = set(), 0, set(), set()
    for S in combinations(V,s+3):
        live = 0
        used = 0
        for a in S:
            live |= used & edges[a]
            used |= edges[a]
        assert live.bit_count() >= 2, ("unrepaired target",S)
        if live.bit_count()!=2:
            continue
        O = full ^ vertmask(S)
        e,f = E[(live & -live).bit_length()-1], E[live.bit_length()-1]
        pair_shapes.add(len(set(e)&set(f)))
        for mark,other in ((e,f),(f,e)):
            marks.add(mark)
            witnesses += 1
            A,B = (O | (1<<v) for v in other)
            a,c = val(A,mark), val(B,mark)
            assert a or c
            assert all(val(A,g)==val(B,g)==0 for g in E if g!=mark)
            kernel_rows.add(prim([c*x-a*y for x,y in zip(row(A),row(B))]))
    basis = {}
    for w in kernel_rows:
        insert(basis,w)
    r = len(basis)
    assert marks==set(E) and pair_shapes=={1}
    assert r==h//2 and {coords[i] for i in basis}==M
    assert witnesses==2*(h//2)*(m-2)
    sat = m//2
    print("b,h,s,m,D,placements,r,path_sat,D_slack:",
          (b,h,s,m,len(E),witnesses,r,sat,comb(m,2)-sat-len(E)),flush=True)

for b, hs in [(2,(3,4,5,8,11,14,18)),(3,(3,4,7,10)),(4,(3,6))]:
    for h in hs:
        test(h,b)
```
