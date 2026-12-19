```python
from itertools import product, combinations, combinations_with_replacement
from collections import Counter
from functools import reduce, lru_cache
from operator import xor

V = range(9)
add = [[(a%3+b%3)%3 + 3*((a//3+b//3)%3) for b in V] for a in V]
neg = [next(b for b in V if add[a][b] == 0) for a in V]
def vsum(xs):
    return reduce(lambda a,b: add[a][b], xs, 0)

# All five-pair histograms at length 17, up to affine spatial changes.
aff = []
for u,v in product(V, repeat=2):
    if (u%3*(v//3)-u//3*(v%3))%3:
        for t in V:
            aff.append(tuple(vsum([t]+[u]*(x%3)+[v]*(x//3)) for x in V))
pool = {h for h in combinations_with_replacement(V,5)
        if all(vsum(c) for c in combinations(h,3))}
reps = []
while pool:
    h = min(pool)
    orbit = {tuple(sorted(p[x] for x in h)) for p in aff}
    assert orbit <= pool
    pool -= orbit
    reps.append((h,len(orbit)))
print("17-term intact-triple-free pair orbits:", reps, flush=True)

# Translate the missing binary label to 0; the seven singletons have labels 1..7.
quad = [I for I in combinations(range(7),4) if not reduce(xor,(i+1 for i in I))]
assert len(quad)==7
binary_perms = []
for a,b,c in product(range(1,8),repeat=3):
    p = tuple(reduce(xor,(v for j,v in enumerate((a,b,c)) if x>>j&1),0)
              for x in range(1,8))
    if len(set(p))==7 and 0 not in p:
        binary_perms.append(tuple(x-1 for x in p))
assert len(binary_perms)==168
A = [[9*((a//9)^(b//9))+add[a%9][b%9] for b in range(72)] for a in range(72)]
N = [9*(a//9)+neg[a%9] for a in range(72)]
def subs(items):
    states = [(0,0)]
    for length,g in items:
        states += [(k+length,A[s][g]) for k,s in states]
    return states

for h,orbit_size in reps:
    H = set(V)-{neg[vsum(c)] for k in (1,4) for c in combinations(h,k)}
    # 4*s_i = (sum of incident Q) - (sum of nonincident Q), and 4=1 mod 3.
    singles = set()
    for qs in product(sorted(H), repeat=7):
        s = tuple(vsum(q if i in I else neg[q] for q,I in zip(qs,quad)) for i in range(7))
        assert tuple(vsum(s[i] for i in I) for I in quad)==qs
        singles.add(s)
    nraw = len(singles)
    nrep = nodes = full = 0
    rem = {mask:subs([(2,x) for i,x in enumerate(h) if not(mask>>i&1)])
           for mask in range(32)}
    while singles:
        s = min(singles)
        singles -= {tuple(s[i] for i in p) for p in binary_perms}
        nrep += 1
        ss = subs([(1,9*(i+1)+v) for i,v in enumerate(s)])
        @lru_cache(None)
        def bad(mask):
            j = mask.bit_count()
            return {N[A[u][v]] for k,u in ss for r,v in rem[mask]
                    if k+r+j in (6,12)}
        assert 0 not in bad(0)
        opts = []
        for i,x in enumerate(h):
            opts.append([(9*r+a,9*r+b) for r in range(8) for a in V
                         for b in [add[x][neg[a]]] if a<=b
                         and 9*r+a not in bad(1<<i) and 9*r+b not in bad(1<<i)])
        order = sorted(range(5),key=lambda i:len(opts[i]))
        def dfs(d, states, chosen):
            global nodes,full
            nodes += 1
            if d==5:
                full += 1
                print("17-term surviving full assignment",s,chosen,flush=True)
                return
            i = order[d]
            for a,b in opts[i]:
                new = {}
                for mask,old in states.items():
                    key = mask|(1<<i)
                    vals = {A[t][z] for t in old for z in (a,b)}
                    if vals & bad(key):
                        break
                    new[key] = vals
                else:
                    dfs(d+1,states|new,chosen+[(i,a,b)])
        dfs(0,{0:{0}},[])
    print("17-term profile",h,"quad holes",sorted(H),"assignments",nraw,
          "binary orbits",nrep,"DFS nodes",nodes,"survivors",full,flush=True)
```

