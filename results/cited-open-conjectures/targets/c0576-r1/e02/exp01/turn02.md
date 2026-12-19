```python
from itertools import combinations, permutations, product
from math import comb, lcm
from functools import lru_cache
from collections import Counter
import time

def mask(xs):
    return sum(1 << x for x in xs)

E = range(8)
B = [mask((i,i+4)) for i in range(4)]
X = B[0] | B[2]
Q = [i|j for i,j in combinations(B,2) if i|j != X]
H = sorted(Q + [mask(s) for s in combinations(E,3)
                if not any(mask(s)&q == mask(s) for q in Q)])
L = [mask(s) for s in combinations(E,2)]
inc = [[i for i,h in enumerate(H) if h&l == l] for l in L]
hp = [[i for i,h in enumerate(H) if h>>p&1] for p in E]
pq = [[next((k for k,l in enumerate(L) if l == (1<<p | 1<<q)), -1)
       for q in E] for p in E]
meet = [[(h&g).bit_count() for g in H] for h in H]
aut = []
for pi in permutations(range(4)):
    if {pi[0],pi[2]} != {0,2}:
        continue
    for flip in product(range(2),repeat=4):
        perm = [pi[p%4]+4*((p//4)^flip[p%4]) for p in E]
        aut.append(tuple(H.index(mask(perm[p] for p in E if h>>p&1)) for h in H))
print("group size",len(aut),flush=True)

# Upper bound the maximum of a nonnegative weighted sum on an interval.
# All weights are nonnegative, total a. Each fixed tall flat requires at
# least t of this mass in its specified subset. Each single such constraint
# gives a rigorous upper bound; take the best.
def mass_bound(vals, constraints, a):
    vmax = max(vals)
    bound = a*vmax
    for S,t in constraints:
        inner = max(vals[p] for p in E if S>>p&1)
        bound = min(bound,t*inner+(a-t)*vmax)
    return bound

def search(a,seconds,node_limit):
    scale = lcm(*range(1,a+1))**2
    f = [comb(t,3)*scale for t in range(a+1)]
    f1 = [v//max(1,t) for t,v in enumerate(f)]
    f2 = [v//max(1,t*t) for t,v in enumerate(f)]
    target = comb(a-1,3)*scale
    @lru_cache(None)
    def row(cap, bounds):
        if not bounds or cap<2:
            return 0
        *rest,top = bounds
        rest = tuple(rest)
        return max([row(cap,rest)] +
                   [f2[t]+row(cap-t+1,rest) for t in range(3,min(top,cap+1)+1)])
    nodes = Counter()
    leaves = []
    end = time.monotonic()+seconds
    def dfs(A,top,first,stab):
        nodes[len(A)] += 1
        if sum(nodes.values())>node_limit or time.monotonic()>end:
            raise TimeoutError
        fixed = dict(A)
        score = sum(f[t] for _,t in A)
        if score>target:
            leaves.append(A)
            return
        if top<3:
            return
        U = [0 if i in fixed else top-int(i<first) for i in range(len(H))]
        for j,t in A:
            for i in range(len(H)):
                U[i] = min(U[i],a+int(meet[j][i]==2)-t)
        slots = [a-1-sum(fixed[j]-1 for j in js if j in fixed) for js in inc]
        if min(slots)<0:
            return
        for js,cap in zip(inc,slots):
            for i in js:
                U[i] = min(U[i],cap+1)
        if score+sum(f[u] for u in U)<=target:
            return
        R = [row(cap,tuple(sorted(U[i] for i in js if U[i]>=3)))
             for js,cap in zip(inc,slots)]
        T = []
        for p in E:
            vals = [0 if p==q else R[pq[p][q]] for q in E]
            constraints = [(H[i]^(1<<p),t) for i,t in A if H[i]>>p&1]
            T.append(min(sum(f1[U[i]] for i in hp[p]),
                         mass_bound(vals,constraints,a)))
        if score+mass_bound(T,[(H[i],t) for i,t in A],a)<=target:
            return
        for t in range(max(U),2,-1):
            # For a tied height use increasing hyperplane indices. An orbit
            # representative for the NEXT index is safe only when the group
            # preserves the eligible suffix. Under ties, therefore use the
            # identity rather than inadvertently throwing away completions.
            grp = stab if not A or t < A[-1][1] else ()
            for i in range(len(H)):
                if U[i]<t or (grp and any(g[i]<i and U[g[i]]>=t for g in grp)):
                    continue
                dfs(A+((i,t),),t,i+1,[g for g in stab if g[i]==i])
    done = True
    try:
        # The hypothesis requires nonsaturation, so every height is <=a-1.
        dfs((),a-1,0,aut)
    except TimeoutError:
        done = False
    return done,dict(nodes),len(leaves),leaves[:2]

for a in range(4,17):
    done,nodes,n,ex = search(a,18,150000)
    print("a",a,"complete",done,"nodes by depth",nodes,
          "negative prefixes surviving necessary tests",n,"examples",ex,flush=True)
    if not done:
        break
```
