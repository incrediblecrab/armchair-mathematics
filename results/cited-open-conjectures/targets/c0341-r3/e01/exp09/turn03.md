```python
from itertools import combinations, permutations, product
from collections import Counter
from functools import lru_cache
from time import monotonic
from pysat.solvers import Minisat22

start = monotonic()
P = list(combinations(range(5), 2))
T = range(len(P))
I = [[len(set(a) & set(b)) for b in P] for a in P]
aut = [tuple(P.index(tuple(sorted((s[a],s[b])))) for a,b in P)
       for s in permutations(range(5))]
reps, seen = [], set()
def walks(w):
    if len(w) == 7:
        if I[w[-1]][w[0]] == 0 and w not in seen:
            reps.append(w)
            seen.update(tuple(s[a] for a in w) for s in aut)
        return
    for t in T:
        if not w or I[w[-1]][t] == 0:
            walks(w+(t,))
walks(())
assert len(reps) == 14
def exactly_one(xs):
    return [list(xs)] + [[-a,-b] for a,b in combinations(xs,2)]

# An outer unit C7 and an inner h-cycle. Hub 7+i sees the closed
# boundary arc from cut i to cut i+1. Fill the inner polygon either
# with a fan triangulation or with a central hub. All nonboundary
# edges are independent subdivision variables, not just entire rings.
def skeleton(arcs, center):
    h = len(arcs)
    p = 0
    E = []
    for i,a in enumerate(arcs):
        E.extend((j%7,7+i) for j in range(p,p+a+1))
        E.append((7+i,7+(i+1)%h))
        p += a
    if center:
        E.extend((7+i,7+h) for i in range(h))
    else:
        E.extend((7,7+i) for i in range(2,h-1))
    return sorted(set(tuple(sorted(e)) for e in E)),7+h+int(center)

def gen_cnf(E,n):
    m = len(E)
    var = lambda e,l: 3*e+l
    base = []
    for e in range(m):
        base.extend(exactly_one([var(e,l) for l in (1,2,3)]))
    adj = [[] for _ in range(n)]
    for e,(a,b) in enumerate(E+[(i,(i+1)%7) for i in range(7)]):
        adj[a].append((b,e))
        adj[b].append((a,e))
    def path(s,w,es):
        for v,e in adj[w[-1]]:
            if v == s and len(w)>=3 and w[1]<w[-1]:
                cyc = es+(e,)
                vs = [f for f in cyc if f<m]
                fixed = len(cyc)-len(vs)
                for ls in product((1,2,3),repeat=len(vs)):
                    if fixed+sum(ls) in (3,5):
                        base.append([-var(f,l) for f,l in zip(vs,ls)])
            elif v>s and v not in w and len(w)<5:
                path(s,w+(v,),es+(e,))
    for s in range(n):
        path(s,(s,),())
    return base

# It suffices to synthesize lengths 1,2,3. An absent edge (or one of
# length >=4) has no Petersen constraint. Restore it with length 3
# unless its ends already have an even walk of length <=2. In that case
# length 2 is safe: an odd walk of length <=3 would already close a
# forbidden odd walk. Thus any actual obstruction has a tested refinement.
def synthesis(E,n,base,w,budget):
    m = len(E)
    var = lambda e,l: 3*e+l
    col = lambda v,a: 3*m+1+10*(v-7)+a
    cc = []
    for v in range(7,n):
        cc.extend(exactly_one([col(v,a) for a in T]))
    for e,(u,v) in enumerate(E):
        for a in ([w[u]] if u<7 else T):
            for b in ([w[v]] if v<7 else T):
                t = I[a][b]
                for l in ((1,3) if t==2 else (1,) if t==1 else (2,)):
                    cc.append([-var(e,l)] + ([-col(u,a)] if u>=7 else [])
                              + ([-col(v,b)] if v>=7 else []))
    deadline = monotonic()+budget
    cnt = 0
    with Minisat22(bootstrap_with=base) as g, Minisat22(bootstrap_with=cc) as c:
        while monotonic()<deadline:
            if not g.solve():
                return "proved_all_extend",cnt,None
            gm = set(g.get_model())
            L = [next(l for l in (1,2,3) if var(e,l) in gm) for e in range(m)]
            if not c.solve(assumptions=[var(e,l) for e,l in enumerate(L)]):
                return "obstruction",cnt,L
            cm = set(c.get_model())
            z = w+tuple(next(a for a in T if col(v,a) in cm) for v in range(7,n))
            # Exclude EVERY decoration served by this hub assignment.
            # Equality fails unless length=2; intersection 1 fails only
            # for length=1; disjointness fails only for length=2.
            block = []
            for e,(u,v) in enumerate(E):
                t = I[z[u]][z[v]]
                block.append(-var(e,2) if t==2 else var(e,1 if t==1 else 2))
            assert not any(b in gm for b in block)
            g.add_clause(block)
            cnt += 1
    return "budget",cnt,None

def compositions(h):
    for cuts in combinations(range(1,7),h-1):
        ps = (0,)+cuts+(7,)
        yield tuple(b-a for a,b in zip(ps,ps[1:]))

def main():
    stats = Counter()
    witnesses = []
    for h,center,cap in [(3,False,1.3),(4,False,1.3),(3,True,1.6),
                         (5,False,1.4),(4,True,1.7),(6,False,1.3),
                         (5,True,1.5),(7,False,1.3),(7,True,1.5)]:
        group = Counter()
        for arcs in compositions(h):
            # For a centered disk or triangle cyclic shifts and reflections
            # are isomorphisms; for a triangulation keep fan apex 7 fixed.
            rot = [arcs,arcs[::-1]]
            if center or h==3:
                rot = [a[j:]+a[:j] for a in rot for j in range(h)]
            else:
                rot = [arcs,(arcs[0],)+arcs[:0:-1]]
            if arcs!=min(rot):
                continue
            E,n = skeleton(arcs,center)
            base = gen_cnf(E,n)
            for o,w in enumerate(reps):
                status,cnt,L = synthesis(E,n,base,w,cap)
                group[status] += 1
                group["hom_boxes"] += cnt
                if L is not None:
                    print("REJECTING DISK",arcs,center,"boundary",w,
                          "lengths",list(zip(E,L)),flush=True)
                    witnesses.append((arcs,center,o))
                if monotonic()-start>252 or len(witnesses)>=5:
                    print("partial group",h,center,dict(group),"earlier",dict(stats),
                          "witnesses",witnesses,flush=True)
                    return
        stats.update(group)
        print("inner hubs",h,"center",center,dict(group),
              "elapsed",round(monotonic()-start,1),flush=True)
    print("total",dict(stats),"witnesses",witnesses)
main()
```
