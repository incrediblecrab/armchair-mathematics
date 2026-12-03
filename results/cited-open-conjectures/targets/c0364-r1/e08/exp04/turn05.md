```python
from collections import Counter
from functools import lru_cache
from itertools import product

@lru_cache(None)
def compositions(total, k):
    if k == 0:
        return ((),) if total == 0 else ()
    return tuple((a,) + b for a in range(total + 1)
                 for b in compositions(total - a, k - 1))

def symbolic_paths(s):
    # x=t-6. Every state except row four has total <=3. Its first
    # three coordinates descend from row three and hence sum to <=3.
    d = (0, s, 2, 3, 6, 3, 2, s, 0)
    layer = [compositions(n, i) for i, n in enumerate(d)]
    layer[4] = tuple(p + (6-u,) for u in range(4) for p in compositions(u, 3))
    assert min(q[3] for q in layer[4]) == 3
    assert max(q[3] for q in layer[5]) == 3

    @lru_cache(None)
    def next_states(i, p):
        return tuple(q for q in layer[i] if all(a >= b for a,b in zip(p,q)))

    def visit(i, path):
        if i == 9:
            yield path
        else:
            for q in next_states(i,path[-1]):
                yield from visit(i+1,path+(q,))
    return visit(1,((),))

def raw_bounds(states, x):
    # Each returned entry is affine in x (no max, clipping or branching
    # on x). Its values at 0 and 1 therefore determine it on the ray.
    p = list(states)
    p[4] = p[4][:3] + (p[4][3]+x,)
    old = [()] + [tuple(a-b for a,b in zip(p[i-1],p[i])) for i in range(1,9)]
    req = [[0] for _ in range(14)]
    for i in range(2,9):
        for j in range(1,i):
            req[i-2].append(sum(old[i][:j])-sum(old[i-1][:j-1]))
            req[7+j-1].append(p[i-1][j-1]-p[i][j])
    for j in (3,10):
        req[j] = [v-x for v in req[j]]
    return req

def coeff(s,t,g,H):
    # g comprises the fourteen actual gaps, not capped cell indices.
    v = list(g)
    v[3] -= t-6
    v[10] -= t-6
    return sum(k for q,k in H.items() if all(a<=b for a,b in zip(q,v)))

def gaps(u):
    return tuple(a-b for a,b in zip(u,u[1:]))

witness = {
    1: ((8,8,8,6,2,2,0,0),(9,9,9,7,3,1,0,0),(16,16,16,10,8,4,1,1)),
    2: ((7,5,5,5,2,2,2,0),(9,7,6,6,3,3,2,0),(14,12,10,8,8,6,4,2))
}

for s in (1,2):
    H = Counter()
    central_min = [100,100]
    for path in symbolic_paths(s):
        a,b = raw_bounds(path,0),raw_bounds(path,1)
        vec = []
        for j,(u,v) in enumerate(zip(a,b)):
            slopes = [q-p for p,q in zip(u,v)]
            assert max(slopes) <= 0
            fixed = max(p for p,m in zip(u,slopes) if m==0)
            assert fixed == max(u) and fixed >= 0
            if j in (3,10):
                central_min[j==10] = min(central_min[j==10],fixed)
            vec.append(fixed)
        H[tuple(vec)] += 1
    print("ALL x>=0: s",s,"paths",sum(H.values()),"constant requirement vectors",
          len(H),"least normalized central requirements",central_min,flush=True)
    l,m,n = witness[s]
    for x in (0,1,10**20):
        L = tuple(a+x*(i<4) for i,a in enumerate(l))
        M = tuple(a+x*(i<4) for i,a in enumerate(m))
        N = tuple(a+x*(2 if i<3 else 1 if i in (3,4) else 0) for i,a in enumerate(n))
        deficit = tuple(sum(L[:i])+sum(M[:i])-sum(N[:i]) for i in range(1,8))
        assert deficit == (s,2,3,6+x,3,2,s)
        c = coeff(s,6+x,gaps(L)+gaps(M),H)
        assert c == {1:15,2:116}[s]
        print("extremizer s,t,c",s,6+x,c,flush=True)
```
