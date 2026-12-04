```python
from itertools import permutations, combinations
from functools import lru_cache
from collections import Counter, defaultdict
from fractions import Fraction as Q
import numpy as np
from scipy.optimize import linprog

T = 0x7ff8eca8eac8e001

@lru_cache(None)
def actions(n):
    N = 1 << n
    ans = []
    for p in permutations(range(n)):
        v = [sum(((x >> i) & 1) << p[i] for i in range(n)) for x in range(N)]
        ans.extend(tuple(y ^ b for y in v) for b in range(N))
    return ans

@lru_cache(None)
def allcells(n):
    spaces = [((), (0,))]
    for i in range(n):
        ext = []
        for B,U in spaces:
            for t in range(1 << i):
                if all(t <= (t ^ u) for u in U):
                    b = (1 << i) | t
                    ext.append((B+(b,), U+tuple(b^u for u in U)))
        spaces += ext
    cells = {}
    for B,U in spaces:
        sizes = Counter(sum(((b>>i)&1)<<j for j,b in enumerate(B)) for i in range(n))
        c = n - sum(k%2 for a,k in sizes.items() if a)
        for t in range(1 << n):
            if all(t <= (t^u) for u in U):
                cells[tuple(sorted(t^u for u in U))] = c
    return cells

def orbits(elts, image, G):
    todo = set(elts)
    ans = []
    while todo:
        a = min(todo)
        o = {image(g,a) for g in G}
        assert o <= todo
        todo -= o
        ans.append(sorted(o))
    return ans

def exact_lp(n,t):
    N = 1 << n
    f = [(t >> x) & 1 for x in range(N)]
    C = {A:c for A,c in allcells(n).items() if all(f[x]==f[A[0]] for x in A)}
    G = [g for g in actions(n) if all((f[x]^f[y]) == (f[0]^f[g[0]]) for x,y in enumerate(g))]
    O = orbits(range(N),lambda g,x:g[x],G)
    D = orbits(C,lambda g,A:tuple(sorted(g[x] for x in A)),G)
    M = [[sum(o[0] in A for A in s) for s in D] for o in O]
    costs = [Q(len(s)*len(s[0])*C[s[0]],N) for s in D]
    r = linprog(np.array(costs,float),A_eq=M,b_eq=np.ones(len(O)),method='highs')
    assert r.success
    q = lambda v: Q(float(v)).limit_denominator(100000)
    w = list(map(q,r.x))
    h = {x:q(v)*N/len(o) for o,v in zip(O,r.eqlin.marginals) for x in o}
    assert min(w)>=0 and all(sum(a*b for a,b in zip(w,row))==1 for row in M)
    assert all(sum(h[x] for x in A)<=len(A)*c for A,c in C.items())
    opt = sum(a*b for a,b in zip(costs,w))
    assert opt==sum(h.values())/N
    prim = [(sum(1<<x for x in s[0]),str(v)) for s,v in zip(D,w) if v]
    dual = [(o[0],str(h[o[0]])) for o in O if h[o[0]]]
    return opt,prim,dual

def degree(n,t):
    return max([0]+[s.bit_count() for s in range(1<<n)
                   if sum((-1)**(((t>>x)&1)+((x&s).bit_count())) for x in range(1<<n))])

for n in range(5,-1,-1):
    N = 1<<n
    tables = Counter()
    for S in combinations(range(6),n):
        free = sum(1<<i for i in S)
        for b in range(64):
            if b&free: continue
            t = sum(((T>>(b | sum(((x>>j)&1)<<i for j,i in enumerate(S))))&1)<<x
                    for x in range(N))
            tables[t]+=1
    assert sum(tables.values())==len(list(combinations(range(6),n)))*2**(6-n)
    while tables:
        t = min(tables)
        vals = [x for x in range(N) if t>>x & 1]
        images = {sum(1<<g[x] for x in vals) for g in actions(n)}
        images |= {((1<<N)-1)^s for s in images}
        count = sum(tables.pop(s,0) for s in images)
        opt,w,h = exact_lp(n,t)
        print(f"free={n} t={t:#x} multiplicity={count} degree={degree(n,t)} cost={opt}")
        print(" w (cell mask in hex, per-copy weight):",[(hex(s),v) for s,v in w])
        print(" h (point-orbit rep, value; omitted=0):",h)
```
