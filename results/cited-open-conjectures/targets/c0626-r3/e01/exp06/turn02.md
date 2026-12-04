```python
from functools import lru_cache
from itertools import product, permutations

def floor_boxes(m):
    # For q = m*h the floor caps sum to at least
    # ceil((10*m*h-5 - 12*(h-1))/h) >= 10*m-11.
    M, K, L = m-1, 5*m, 10*m-11
    branches = []
    for Y in sorted(range(K+1), key=lambda s: abs(K-2*s)):
        r = (2*Y, 2*Y, -Y, -Y, -Y, -3*Y)
        for d in product(*(tuple(z for z in (v%m, v%m-m) if -M <= z <= M) for v in r)):
            lo = tuple(max(0, -z) for z in d)
            if sum(d) == K-2*Y and sum(lo) <= Y:
                branches.append((Y,d,lo))

    def witness(c):
        for Y,d,lo in branches:
            hi = tuple(min(b,a-z) for a,b,z in zip(c[:6],c[6:],d))
            if any(u<l for u,l in zip(hi,lo)) or sum(hi)<Y:
                continue
            left = Y-sum(lo)
            y = list(lo)
            for i in range(6):
                take = min(left,hi[i]-lo[i])
                y[i] += take
                left -= take
            x = tuple(t+z for t,z in zip(y,d))
            assert left == 0 and sum(x)+sum(y) == K
            assert all((Y+d[i]+(d[5] if i<2 else 0))%m == 0 for i in range(5))
            return x+tuple(y)
        return None

    def canon(c):
        P = list(zip(c[:6],c[6:]))
        def order(P):
            T = sorted(P[:2],reverse=True)+sorted(P[2:5],reverse=True)+P[5:]
            return tuple(a for a,b in T)+tuple(b for a,b in T)
        return max(order(P),order([(b,a) for a,b in P]))

    bad = set()
    @lru_cache(None)
    def visit(c):
        w = witness(c)
        if w is None:
            bad.add(c)
            return
        l,h = 0,M
        while h-l>1:
            k = (l+h)//2
            v = witness(tuple(max(0,t-k) for t in c))
            if v is None:
                h = k
            else:
                l,w = k,v
        for i,t in enumerate(w):
            if t and sum(c)-c[i]+t-1 >= L:
                visit(canon(c[:i]+(t-1,)+c[i+1:]))
    visit((M,)*12)
    print("base",m,"floor threshold",L,"boxes",visit.cache_info().currsize,"bad",len(bad))
    for c in sorted(bad,key=lambda c:(-sum(c),c)):
        print(" sum",sum(c),"nonfull base caps (side, 1-based direction, cap):",
              [(("A","B")[i//6], i%6+1,t) for i,t in enumerate(c) if t!=M])
    visit.cache_clear()

for m in (8,9):
    floor_boxes(m)
```
