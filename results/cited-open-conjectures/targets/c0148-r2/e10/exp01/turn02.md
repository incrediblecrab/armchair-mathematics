```python
from collections import Counter, defaultdict
from functools import cache
from itertools import combinations
from math import comb, factorial

BITS = 112
B = 1 << BITS

@cache
def parts(n, cap):
    if n == 0:
        return ((),)
    return tuple((j,) + s for j in range(min(n, cap), 0, -1)
                 for s in parts(n-j, j))

def dominated(x, y):
    return all(sum(x[:i]) <= sum(y[:i]) for i in range(1, len(x)+1))

def digits(x):
    out = []
    while x:
        d = x % B
        if d > B//2:
            d -= B
        out.append(d)
        x = (x-d)//B
    return out

def graphs(r):
    rho = tuple(sorted((*range(1, r+1), 2, r), reverse=True))
    lens = [sum(x >= i for x in rho) for i in range(1, r+1)]
    cells = [(i,j) for i in reversed(range(r)) for j in range(lens[i])]
    idx = {u:a for a,u in enumerate(cells)}
    G = set()
    special = []
    for a,(i,j) in enumerate(cells):
        G.update((a,idx[i,k]) for k in range(j+1,lens[i]))
        if i:
            G.update((a,idx[i-1,k]) for k in range(j))
            e = lens[i]-1-j-sum(w>j for w in lens[i+1:])
            if not e:
                G.add((a,idx[i-1,j]))
            if e == 2:
                special.append((a,idx[i-1,j]))
    (a,c), = special
    return rho, (G-{(a+1,c)}, G, G|{(a,c)})

def skew_specs(lam):
    # s_{lam/kappa}[x-y] = x^h (-y)^v (x-y)^c for a broken ribbon.
    def gen(i, prev, k, h, v, size):
        if i == len(lam):
            yield tuple(x for x in k if x), h, v, size-h-v
            return
        ov = max(0,lam[i]-prev)
        if ov >= 2:
            return
        for a in range(min(lam[i],prev)+1):
            z = lam[i]-a
            yield from gen(i+1, a, k+[a], h+max(0,z-1), v+ov, size+z)
    return gen(0,lam[0],[],0,0,0)

def pack(rho):
    n = sum(rho)
    order = [x for x in parts(n,n) if dominated(x,rho)]
    A = sum(comb(z,2) for z in rho)
    D = A + sum(i*z for i,z in enumerate(rho))
    def eps(x):
        return 1+(1-B)*sum((B**z-1)*B**i for i,z in enumerate(x))
    er = eps(rho)
    acc = defaultdict(int)
    vals = {}
    for lam in order:
        specs = list(skew_specs(lam))
        if lam == rho:
            f = B**A
            for i,z in enumerate(lam):
                for j in range(z):
                    b = 1+sum(y>j for y in lam[i+1:])-(z-1-j)
                    assert b > 0
                    f *= (B**b-1)//(B-1)
        else:
            rhs = sum(acc[k] * (-B)**v * (1-B)**c for k,h,v,c in specs)
            f, rem = divmod(rhs,er-eps(lam))
            assert rem == 0, (rho,lam)
        vals[lam] = f
        for k,h,v,c in specs:
            acc[k] += f * B**h * (-1)**v * (B-1)**c
    polys = [digits(f) for f in vals.values()]
    mass = max(sum(map(abs,p)) for p in polys)
    count_k = sum(len(parts(j,j)) for j in range(n+1))
    # Bound l1 of each candidate polynomial recurrence residual, so
    # zero at B certifies the polynomial identity, not just one evaluation.
    assert mass*(8*n + len(order)*count_k*4**n) < B
    assert max(map(len,polys)) <= D+1
    print("packed:", rho, "D", D, "targets",len(order),
          "positive,negative",sum(d>0 for p in polys for d in p),
          sum(d<0 for p in polys for d in p), flush=True)
    return vals

def sw_engine(n,E,maxrow):
    full = (1<<n)-1
    hi = [sum(1<<j for i,j in E if i==a) for a in range(n)]
    m = [max([i]+[j for a,j in E if a==i]) for i in range(n)]
    rows = {0: ()}
    bylen = defaultdict(list)
    for k in range(1,maxrow+1):
        for s in combinations(range(n),k):
            if all(m[x]<y for x,y in zip(s,s[1:])):
                mask = sum(1<<i for i in s)
                rows[mask] = s
                bylen[k].append(mask)
        if not bylen[k]:
            break
    @cache
    def allowed(prev,k):
        return tuple(v for v in bylen[k] if not (prev&v)
                     and all(m[y]>=x for x,y in zip(rows[prev],rows[v])))
    def coeff(lam):
        if not bylen[lam[0]]:
            return 0
        length = {}
        z = n
        for k in lam:
            length[z] = k
            z -= k
        @cache
        def walk(R,prev):
            if not R:
                return 1
            total = 0
            used = full ^ R
            for v in allowed(prev,length[R.bit_count()]):
                if v&R == v:
                    tail = walk(R^v,v)
                    if tail:
                        inv = sum((used&hi[y]).bit_count() for y in rows[v])
                        total += tail << (BITS*inv)
            return total
        ans = walk(full,0)
        walk.cache_clear()
        return ans
    return coeff

for r in (3,4):
    rho, (H,G,K) = graphs(r)
    n = sum(rho)
    packed = pack(rho)
    solvers = [sw_engine(n,E,rho[0]+1) for E in (H,G,K)]
    assert factorial(n) < B//2
    selected = (list(parts(n,n)) if r==3 else
                [rho, (4,4,3,2,1,1,1), (4,3,3,2,2,1,1),
                 (3,3,3,3,2,2), (2,)*8, (1,)*16])
    exactcancel = 0
    worst = (0,None)
    for lam in selected:
        h,g,k = [solver(lam) for solver in solvers]
        assert h == packed.get(lam,0), ("H versus packed",r,lam)
        assert B*h == (1+B)*g-k, ("signed versus packed",r,lam)
        hp,gp,kp = map(digits,(h,(1+B)*g,k))
        for d,(x,y) in enumerate(zip(gp,kp)):
            if x == y > 0:
                exactcancel += 1
                if x>worst[0]:
                    worst = (x,(lam,d))
        if hp and (r==4 or lam in (rho,(1,)*n)):
            lo = next(i for i,x in enumerate(hp) if x)
            hi = len(hp)-1
            print("SW",r,lam,"normalized support/endpoints/center",
                  (lo,hi),(hp[lo],hp[hi]),hp[(lo+hi)//2], flush=True)
    print("SW matched",len(selected),"shapes at r =",r,
          "; exact positive-term cancellations in q*f:",exactcancel,
          "largest",worst,flush=True)
```
