```python
from collections import Counter
from functools import lru_cache
from itertools import accumulate, product
import numpy as np
from sympy import Matrix

def geometry(n):
    V = [(i,j) for i in range(n+1) for j in range(n+1-i)]
    I = [v for v in V if min(*v,n-sum(v)) > 0]
    D = ((1,0),(0,1),(-1,1),(-1,0),(0,-1),(1,-1))
    def step(v,t):
        a,b = D[t%6]
        return v[0]+a,v[1]+b
    E,R = {},[]
    for v in V:
        for t in range(3):
            w,x,y = (step(v,z) for z in (t,t-1,t+1))
            if all(u in V for u in (w,x,y)):
                E[frozenset((v,w))] = len(R)
                R.append((v,w,x,y))
    def edge(v,t):
        return E[frozenset((v,step(v,t)))]
    P = [tuple((edge(v,t),edge(v,t+3)) for t in (0,2,4)) for v in I]
    A = [tuple(int(u==v)+int(u==w)-int(u==x)-int(u==y) for u in I)
         for v,w,x,y in R]
    return V,I,R,P,A

def certify(n):
    _,I,R,P,A = geometry(n)
    k,m = len(I),len(R)
    mat = np.array(A,dtype=np.int8)
    @lru_cache(maxsize=90000)
    def full(rows):
        if len(rows)<k:
            return False
        # Every k-row determinant has absolute value <= 2**k < 65537.
        piv = {}
        for r in rows:
            x = list(A[r])
            for i in range(k):
                h = x[i]%65537
                if not h:
                    continue
                if i not in piv:
                    d = pow(h,-1,65537)
                    piv[i] = [(v*d)%65537 for v in x[i:]]
                    break
                for j,v in enumerate(piv[i],i):
                    x[j] -= h*v
            if len(piv)==k:
                return True
        return False

    stats = Counter()
    max_slack = 0
    for mask in range(1,1<<k):  # No symmetry reduction.
        parity = [(mask>>j)&1 for j in range(k)]
        root = tuple(int(z) for z in (mat@np.array(parity,dtype=np.int8))%2)
        def rank_at(s):
            return full(tuple(r for r in range(m) if not s[r]))
        if not rank_at(root):
            stats["root_rank_leaves"] += 1
            continue
        X = np.array(list(product(*[(-1,1) if p else (-2,0,2) for p in parity])),
                     dtype=np.int8)
        delta = np.ascontiguousarray(mat@X.T)
        def bits(b):
            return int.from_bytes(np.packbits(b,bitorder="little").tobytes(),"little")
        allow = [{v:bits(delta[r]>=-v) for v in range(root[r],10,2)} for r in range(m)]
        universe = (1<<len(X))-1
        todo,visited = [root],set()
        while todo:
            s = todo.pop()
            if s in visited:
                continue
            visited.add(s)
            max_slack = max(max_slack,max(s))
            if not rank_at(s):
                stats["nonroot_rank_leaves"] += 1
                continue
            good = universe
            for r,v in enumerate(s):
                # |(A*x)_r| <= 8. Only the bitset lookup is clipped;
                # the lower bounds used in every branch are uncapped.
                good &= allow[r][min(v,8+root[r])]
            if good.bit_count()>=4:
                stats["four_hive_leaves"] += 1
                continue
            if max(s)>20:
                stats["unresolved_large"] += 1
                continue
            best = None
            for ps in P:
                ds = [s[a]-s[b] for a,b in ps]
                if min(ds)==max(ds):
                    continue
                assert len({d%2 for d in ds})==1
                children = []
                for t in range(min(ds),max(ds)+1,2):
                    q = list(s)
                    for d,(a,b) in zip(ds,ps):
                        q[a] += max(t-d,0)
                        q[b] += max(d-t,0)
                    assert sum(q)>sum(s)
                    children.append(tuple(q))
                key = (len(children),-min(sum(q)-sum(s) for q in children))
                if best is None or key<best[0]:
                    best = key,children
            if best is None:
                stats["unresolved_balanced"] += 1
            else:
                stats["branch_nodes"] += 1
                todo.extend(best[1])
    print("rank",n,"nonzero parity masks",(1<<k)-1,"nodes",dict(stats),
          "largest lower bound visited",max_slack,flush=True)

def near_miss():
    n = 5
    V,I,R,_,A = geometry(n)
    lam,mu,nu = (3,3,1,0,0),(4,3,2,1,0),(6,4,4,2,1)
    def enumerate_hives(M):
        a,b,c = [list(accumulate((M*x for x in side),initial=0))
                 for side in (lam,mu,nu)]
        h = {(i,0):a[i] for i in range(n+1)}
        found = set()
        def visit(j,prev):
            if j>n:
                if all(h[v]+h[w]>=h[x]+h[y] for v,w,x,y in R):
                    found.add(tuple(h[v] for v in I))
                return
            target = a[-1]+b[j]-c[j]
            # Horizontal edge increments interlace with the preceding row
            # by the two oblique rhombus inequalities.
            ranges = [range(y,x+1) for x,y in zip(prev,prev[1:])]
            for row in product(*ranges):
                if sum(row)!=target:
                    continue
                for i,z in enumerate(accumulate(row,initial=c[j])):
                    h[i,j] = z
                visit(j+1,row)
        visit(1,tuple(M*x for x in lam))
        return found
    base,doubled = enumerate_hives(1),enumerate_hives(2)
    sums = {tuple(x+y for x,y in zip(a,b)) for a in base for b in base}
    H = (18,26,31,21,27,22)
    ids = (1,4,18,21,22,28)
    h = dict(zip(I,H))
    for j in range(n+1):
        h[j,0] = 2*sum(lam[:j])
        h[0,j] = 2*sum(nu[:j])
        h[n-j,j] = 2*(sum(lam)+sum(mu[:j]))
    slacks = [h[v]+h[w]-h[x]-h[y] for v,w,x,y in R]
    det = Matrix([A[r] for r in ids]).det()
    assert H in doubled-sums and min(slacks)>=0 and all(slacks[r]==0 for r in ids) and det
    print("near miss:",lam,mu,nu,"interiors",I,"base",sorted(base),
          "doubled count",len(doubled),"distinct pair sums",len(sums),
          "doubled non-sums",sorted(doubled-sums),
          "tight minor at H",ids,"determinant",det,flush=True)

near_miss()
for n in (5,6):
    certify(n)
```
