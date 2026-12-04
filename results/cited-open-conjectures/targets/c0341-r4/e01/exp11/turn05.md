```python
from itertools import product, combinations
from collections import Counter
from threading import Timer
from time import monotonic
from pysat.solvers import Glucose4

# Look for a finite row-extension certificate: one boundary profile for
# each vertical matching mask, up to a common permutation of five colors.
# Such a certificate allows arbitrary height, not just the sampled heights.
start = monotonic()

def rowtypes(p, r):
    for H in range(1 << p):
        succ = ((H << 1) & ((1 << p)-1)) | (H >> (p-1))
        if H & succ:
            continue
        free = ((1 << p)-1) ^ (H | succ)
        M = free
        while True:
            yield H, M
            if M == 0:
                break
            M = (M-1) & free

def cell(m, i):
    return (0, 0) if i == 0 else (m, i)

def row(p, r, H, M):
    edges, ins, outs = set(), set(), set()
    down = sum(1 << x for x in range(p) if (x+r) % 2)
    dm, um = M & down, M & (((1 << p)-1) ^ down)
    for m in (2, 3):
        n = p*m
        def name(x, kind, j, s):
            x %= n
            return (*cell(m, x//p), x%p, kind, j, s)
        def local(x):
            z = x % p
            if (M >> z) & 1:
                a, b = [name(x, 'V', j, 0) for j in (0, 1)]
                edges.add(tuple(sorted((a, b))))
                return a, b, (a, b)
            s = 0 if (H >> z) & 1 else 1 if (H >> ((z-1)%p)) & 1 else -1
            if s < 0:
                v = name(x, 'U', 0, 0)
                return v, v, (v,)
            e = x-s
            for j in (0, 1):
                edges.add(tuple(sorted((name(e,'H',j,0), name(e,'H',j,1)))))
                edges.add(tuple(sorted((name(e,'H',0,j), name(e,'H',1,j)))))
            j = (x+r)%2
            h = name(e,'H',j,s)
            return h, h, (name(e,'H',1-j,s),)
        ports = [local(x) for x in range(n)]
        for x in range(n):
            z = x%p
            if not (H >> z) & 1:
                edges.add(tuple(sorted((ports[x][1],ports[(x+1)%n][0]))))
            incoming = (x+r)%2
            for j, v in enumerate(ports[x][2]):
                # The seam profile is indexed by the parity of the lower row.
                profile = ((1-r,dm) if incoming else (r,um))
                site = (*cell(m,x//p),z,j)
                (ins if incoming else outs).add((profile,site,v))
    return sorted(edges), sorted(ins), sorted(outs)

def run(p, seconds):
    ids = {}; masks = {}; profiles = {}; instances = []
    sat = Glucose4()
    def atom(key):
        if key not in ids: ids[key] = len(ids)+1
        return ids[key]
    def clause(c): sat.add_clause(list(c))
    def mask(key):
        if key not in masks:
            a = tuple(atom((key,j)) for j in range(5))
            for s in combinations(a,4): clause(s)
            for s in combinations(a,3): clause(-i for i in s)
            masks[key] = a
        return masks[key]
    def disj(a,b):
        for i,j in zip(a,b): clause((-i,-j))
    def boundary(prof,site):
        a = mask(('profile',prof,site))
        profiles.setdefault(prof,{})[site] = a
        return a
    def one(a):
        clause(a)
        for i,j in combinations(a,2): clause((-i,-j))
    def perm(key):
        a = [[atom(('perm',key,i,j)) for j in range(5)] for i in range(5)]
        for v in a: one(v)
        for v in zip(*a): one(v)
        return a
    for r in (0,1):
        for H,M in rowtypes(p,r):
            t = (r,H,M)
            E,I,O = row(p,r,H,M)
            pi = perm(t)
            def col(v): return mask(('row',t,v))
            for u,v in E: disj(col(u),col(v))
            for prof,site,v in I: disj(boundary(prof,site),col(v))
            for prof,site,v in O:
                a,b = boundary(prof,site),col(v)
                for i,j in product(range(5),repeat=2):
                    clause((-pi[i][j],-a[i],b[j]))
            instances.append((t,E,I,O,pi))
    for prof,sites in profiles.items():
        first = min(sites)
        for j in (0,1): clause((sites[first][j],))
        other = (*first[:-1],1)
        if other in sites:
            for j in (2,3): clause((sites[other][j],))
        # Two half-rails of a vertically matched endpoint must be disjoint.
        for key,a in sites.items():
            if key[-1]==1: disj(sites[(*key[:-1],0)],a)
    print("solving period",p,"row types",len(instances),"profiles",len(profiles),
          "variables",len(ids),flush=True)
    timer = Timer(seconds,sat.interrupt); timer.daemon=True; timer.start()
    try: result = sat.solve_limited(expect_interrupt=True)
    finally: timer.cancel()
    print("profile result",p,result,"elapsed",round(monotonic()-start,1),flush=True)
    if result is not True:
        sat.delete(); return
    sol = set(sat.get_model()); sat.delete()
    def bits(a): return sum(1<<j for j,x in enumerate(a) if x in sol)
    assert all(bits(a).bit_count()==2 for a in masks.values())
    actual_profiles = {q:{s:bits(a) for s,a in sites.items()} for q,sites in profiles.items()}
    for t,E,I,O,pi in instances:
        f = {v:bits(masks['row',t,v]) for u,v0 in E for v in (u,v0)}
        permut = [next(j for j in range(5) if pi[i][j] in sol) for i in range(5)]
        assert sorted(permut)==list(range(5))
        assert all(not f[u]&f[v] for u,v in E)
        assert all(not actual_profiles[q][s]&f[v] for q,s,v in I)
        for q,s,v in O:
            a = actual_profiles[q][s]
            assert f[v]==sum(1<<permut[i] for i in range(5) if (a>>i)&1)
    print("verified row extension",p,len(instances),flush=True)
    if p==2:
        for q,sites in sorted(actual_profiles.items()):
            print("seam",q,sorted(sites.items()),flush=True)

for p,secs in [(2,50),(4,95),(6,68)]:
    run(p,secs)
```
