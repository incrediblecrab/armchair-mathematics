```python
from collections import Counter
from functools import cache
from itertools import combinations
from math import gcd
from sympy import Matrix

# Finish the positive-ninth-part slice of the same ribbon search.
# The primitive nonrectangular ranks >=5 were screened in turn 6.
# Check the small primitive factors by exact GT vertex arithmetic.
def vertex_test(r, rectangle=None):
    nodes = [(i,j) for i in range(1,r+1) for j in range(i)]
    def anchor(i,j):
        if rectangle is not None:
            if j+r-i < rectangle:
                return (r,0)
            if j >= rectangle:
                return (r,r-1)
        return (i,j)
    names = list(dict.fromkeys(anchor(*n) for n in nodes))
    ids = {n:names.index(anchor(*n)) for n in nodes}
    edges = set()
    for i in range(1,r):
        for j in range(i):
            x,y,z = (ids[n] for n in ((i+1,j),(i,j),(i+1,j+1)))
            edges.update((u,v) for u,v in ((x,y),(y,z)) if u!=v)
    edges = sorted(edges)
    n = len(names)

    @cache
    def minor_gcd(cols):
        if not cols:
            return 1
        if len(cols)>r-2:
            return 0
        A = Matrix(cols).T
        g = 0
        for rows in combinations(range(r-2),len(cols)):
            g = gcd(g,int(A.extract(rows,range(len(cols))).det()))
            if g==1:
                break
        return g

    seen, hist = set(), Counter()
    for mask in range(1<<len(edges)):
        parent = list(range(n))
        def root(v):
            while parent[v]!=v:
                v = parent[v]
            return v
        m = mask
        while m:
            bit = m & -m
            x,y = edges[bit.bit_length()-1]
            x,y = root(x),root(y)
            parent[max(x,y)] = min(x,y)
            m -= bit
        c = tuple(root(x) for x in range(n))
        if c in seen:
            continue
        seen.add(c)
        if rectangle is not None and c[ids[r,0]]==c[ids[r,r-1]]:
            continue
        verts = set(c)
        adj = {v:set() for v in verts}
        for u,v in edges:
            if c[u]!=c[v]:
                adj[c[u]].add(c[v])
        # Distinct components must admit strict inequalities between them.
        left = verts.copy()
        while left:
            leaves = {v for v in left if not adj[v]&left}
            if not leaves:
                break
            left -= leaves
        if left:
            continue
        fixed = {c[ids[r,j]] for j in range(r)} | {c[ids[1,0]]}
        free = sorted(verts-fixed)
        # One unknown per free equality component. Every intermediate row
        # sum is integral; components touching the top or bottom are integral.
        cols = tuple(sorted(tuple(sum(c[ids[i,j]]==v for j in range(i))
                                  for i in range(2,r)) for v in free))
        g = minor_gcd(cols)
        if g:
            hist[g] += 1
            if g!=1:
                print("nonprimitive vertex system",r,rectangle,cols,g,flush=True)
                return hist
    return hist

for r,k in [(2,None),(3,None),(4,None),(5,2),(5,3)]:
    hist = vertex_test(r,k)
    print("GT rank",r,"rectangular height restriction",k,
          "full-column-rank equality patterns by maximal-minor gcd",dict(hist),
          flush=True)

@cache
def kost(k,w):
    if not w:
        return int(not k)
    if len(k)>len(w) or sum(k)!=sum(w):
        return 0
    if any(sum(k[:i])<sum(w[:i]) for i in range(1,len(w))):
        return 0
    gaps = tuple(x-y for x,y in zip(k,k[1:]+(0,)))
    def remove(i,left,s):
        if i==len(k):
            return kost(tuple(x for x in s if x),w[:-1]) if left==0 else 0
        return sum(remove(i+1,left-z,s+(k[i]-z,))
                   for z in range(max(0,left-sum(gaps[i+1:])),min(gaps[i],left)+1))
    return remove(0,w[-1],())

# Independent finite check for primitive rectangular factors in ranks 6..9.
# Here every content is in [1,g-1]. For width g>r, its sorted entries
# satisfy w_k>=2 and w_(k+1)<=g-2 by the total kg. Subtract 1 from the
# first k entries: the smaller content is still nondegenerate, and inserting
# the column (1,...,k) injects its tableaux into the original fiber.
# For g<=r the most dominant admissible content minimizes K.
for r in range(6,10):
    minima = []
    for k in range(2,r-1):
        cases = []
        for g in range(2,r+1):
            extra = k*g-r
            if not 0<=extra<=r*(g-2):
                continue
            w = []
            for _ in range(r):
                x = min(extra,g-2)
                w.append(1+x)
                extra -= x
            assert not extra
            cases.append((kost((g,)*k,tuple(w)),g,tuple(w)))
        minima.append((k,min(cases)[0]))
    print("rank",r,"rectangular heights and exact minima for widths <= rank",
          minima,flush=True)
    assert all(v>=4 for k,v in minima)

# Rebuild two examples far outside the width-deficit 0..2 slice. Use the
# ordinary LR rule directly on the nine-row stretched skew shape. No
# determinant cancellation, GT integrality, or stretching formula in count.
def lr(a,mu,M):
    h = len(mu)
    target = tuple(M*x for x in mu)
    @cache
    def visit(i,p,upper):
        if i==9:
            return (int(p==target),[()] if M==1 and p==target else [])
        length = M*a[i]
        rem = 8-i
        lower = [max(0,target[j+rem]-p[j]) if j+rem<h else 0 for j in range(h)]
        cap = [target[0]-p[0]] + [
            min(target[j]-p[j],p[j-1]-p[j]) for j in range(1,h)]
        if any(x>y for x,y in zip(lower,cap)):
            return 0,[]
        x = [0]*h
        def row(j,left):
            if j<0:
                if left:
                    return 0,[]
                w = tuple(j+1 for j in reversed(range(h)) for _ in range(x[j]))
                if any(u>=v for u,v in zip(upper,w[:M])):
                    return 0,[]
                count,paths = visit(i+1,tuple(u+v for u,v in zip(p,x)),w[-M:])
                return count,([(''.join(map(str,w)),)+path for path in paths] if M==1 else [])
            count,paths = 0,[]
            for z in range(max(lower[j],left-sum(cap[:j])),
                           min(cap[j],left-sum(lower[:j]))+1):
                x[j] = z
                n,ws = row(j-1,left-z)
                count += n
                paths.extend(ws)
            return count,paths
        return row(h-1,length)
    ans = visit(0,(0,)*h,())
    visit.cache_clear()
    return ans

for k,w in [((4,2),(2,2,2)),((3,1),(1,1,1,1))]:
    q = 4
    a = tuple(q+x for x in w+(0,)*(9-len(w)))
    mu = tuple(q+x for x in k+(0,)*(9-len(k)))
    lam = tuple(sum(x-1 for x in a[i+1:]) for i in range(9))
    nu = tuple(x+y for x,y in zip(a,lam))
    results = [lr(a,mu,M) for M in (1,2,3)]
    counts = [n for n,ws in results]
    assert counts==[kost(tuple(M*x for x in k),tuple(M*x for x in w))
                    for M in (1,2,3)]
    print("q, a, lambda, mu, nu",q,a,lam,mu,nu,
          "base reverse-row words",['/'.join(path) for path in results[0][1]],
          "ordinary F(1), F(2), F(3)",counts,flush=True)
```
