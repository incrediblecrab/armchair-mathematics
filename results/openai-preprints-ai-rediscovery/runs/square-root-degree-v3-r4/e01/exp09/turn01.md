```python
from math import comb, factorial, prod
from functools import lru_cache
from itertools import product
from time import monotonic

# Drop only the constraints coupling distinct weights of the size-6 block.
# Enumerate the degree <= 9 slices on (7,8) by their high z-differences.
a, b, c, d = 6, 7, 8, 9
rows = tuple(range(1 << (c + 1)))
def bit(r, z):
    return (r >> z) & 1
diff = [[sum((-1)**(k-z)*comb(k,z)*bit(r,z) for z in range(k+1))
         for r in rows] for k in range(c+1)]
@lru_cache(None)
def split(k, dom):
    g = {}
    for r in dom:
        g.setdefault(diff[k][r], []).append(r)
    return {v:tuple(rs) for v,rs in g.items()}

F = factorial(b)
@lru_cache(None)
def interpolation(I):
    return tuple(tuple(F * prod(y-j for j in I if j!=i) //
                       prod(i-j for j in I if j!=i) for i in I)
                 for y in range(b+1))

@lru_cache(None)
def rowbest(dom, h):
    return max(sum(comb(c,z)*(1-2*bit(r,z))*(h+c-2*z)
                   for z in range(c+1)) for r in dom)

best = [-10**20]*(a+1)
counts = [0]*(c+1)
number = 0
start = monotonic()
def visit(k, doms):
    global number
    counts[k] += 1
    if k <= d-b:
        number += prod(map(len,doms))
        for x in range(a+1):
            t = sum(comb(b,y)*rowbest(dom,a+b-2*(x+y))
                    for y,dom in enumerate(doms))
            best[x] = max(best[x],t)
        return
    gs = [split(k,dom) for dom in doms]
    order = [0,b,1,b-1,2,b-2,3,b-3]
    I = tuple(sorted(sorted(order,key=lambda y:len(gs[y]))[:d-k+1]))
    W = interpolation(I)
    J = tuple(y for y in range(b+1) if y not in I)
    for vs in product(*(gs[i] for i in I)):
        nxt = [None]*(b+1)
        for i,v in zip(I,vs):
            nxt[i] = gs[i][v]
        for j in J:
            q = sum(w*v for w,v in zip(W[j],vs))
            if q % F or q//F not in gs[j]:
                break
            nxt[j] = gs[j][q//F]
        else:
            visit(k-1,tuple(nxt))

visit(c,(rows,)*(b+1))
T = sum(comb(a,x)*v for x,v in enumerate(best))
print("slice count",number,"nodes by k",counts,"seconds",monotonic()-start)
print("exact optimal slice numerators by omitted weight",best)
print("T upper bound",T,"target",3*2**21,"excludes winner",T<=3*2**21)
```
