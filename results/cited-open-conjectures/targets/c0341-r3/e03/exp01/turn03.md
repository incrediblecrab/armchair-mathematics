```python
from itertools import combinations, permutations, product
from time import monotonic
from pysat.solvers import Minisat22

# No manifest was supplied. Test a reconstructible superset by hub count:
# all heptagonal disks with two or three interior branch vertices after
# suppressing private paths. Length >=4 imposes no Petersen constraint.
P = [sum(1 << x for x in t) for t in combinations(range(5), 2)]
laws = [(5,41,42,82,84), (9,37,42,82,84)]
def pair(u,v):
    return min(u,v), max(u,v)

def rim_sym(law):
    def act(m,s,r):
        return sum(1 << ((s*i+r)%7) for i in range(7) if m>>i&1)
    return [(s,r) for s in (1,-1) for r in range(7)
            if tuple(sorted(act(m,s,r) for m in law)) == law]

def compositions(n,k):
    if k==1:
        yield (n,)
    else:
        for i in range(n+1):
            for tail in compositions(n-i,k-1):
                yield (i,)+tail

# A thin neighborhood of the connected interior core has a boundary
# contour. Noncrossing spokes are contained in a triangulated collar:
# each successive contour corner gets a closed interval of rim vertices,
# sharing its last vertex with the next interval. Zero widths are allowed.
def templates(H, contour, law):
    hubs=sorted(set(contour))
    autos=[dict(zip(hubs,p)) for p in permutations(hubs)
           if {pair(dict(zip(hubs,p))[u],dict(zip(hubs,p))[v]) for u,v in H}==H]
    syms=rim_sym(law)
    raw=set()
    for r in range(7):
        for widths in compositions(7,len(contour)):
            i=r
            S=set()
            for u,w in zip(contour,widths):
                S.update(((i+j)%7,u) for j in range(w+1))
                i+=w
            raw.add(tuple(sorted(S)))
    reps={min(tuple(sorted(((s*i+r)%7,a[u]) for i,u in S))
              for s,r in syms for a in autos) for S in raw}
    return len(raw), sorted(reps)

def experiment(H,contour,law,seconds):
    start=monotonic()
    hubs=sorted(set(contour))
    n=max(hubs)+1
    R={pair(i,(i+1)%7) for i in range(7)}
    E=sorted(H|{(i,u) for i in range(7) for u in hubs})
    fixed=[sum(1<<j for j,m in enumerate(law) if m>>i&1) for i in range(7)]
    raw,Ts=templates(H,contour,law)
    V={(e,l):4*i+l for i,e in enumerate(E) for l in (1,2,3,4)}
    # V[e,4] means present, not length four.
    with Minisat22() as sat:
        for e in E:
            a,b,c,p=(V[e,l] for l in (1,2,3,4))
            for x,y in combinations((a,b,c),2): sat.add_clause([-x,-y])
            for x in (a,b,c): sat.add_clause([-x,p])
            sat.add_clause([-p,a,b,c])
        for e in H: sat.add_clause([V[e,4]])

        # Exactly exclude core cycles whose expanded length is 3 or 5.
        all_edges=set(E)|R
        for t in (3,4,5):
            patterns=[p for p in product((1,2,3),repeat=t) if sum(p) in (3,5)]
            for vs in combinations(range(n),t):
                for rest in permutations(vs[1:]):
                    if rest[0]>rest[-1]: continue
                    w=(vs[0],)+rest
                    es=[pair(w[i-1],w[i]) for i in range(t)]
                    if not all(e in all_edges for e in es): continue
                    for pat in patterns:
                        if all(e not in R or l==1 for e,l in zip(es,pat)):
                            sat.add_clause([-V[e,l] for e,l in zip(es,pat) if e not in R])

        # Seek a disk that forbids EVERY assignment extending this law.
        # Length 1 forbids overlap; 2 forbids disjointness; 3 forbids equality.
        for assignment in product(P,repeat=len(hubs)):
            vals=fixed+list(assignment)
            clause=[]
            for e in E:
                x,y=map(vals.__getitem__,e)
                clause.append(V[e,1 if x&y else 2])
                if x==y: clause.append(V[e,3])
            sat.add_clause(clause)

        done=0
        for S in Ts:
            allowed=set(S)|H
            assumptions=[-V[e,4] for e in E if e not in allowed]
            while monotonic()-start<seconds:
                sat.conf_budget(3000)
                ans=sat.solve_limited(assumptions=assumptions)
                if ans is not None: break
            else:
                return raw,len(Ts),done,"unfinished"
            if ans:
                model=set(sat.get_model())
                paths=[(u,v,l) for u,v in E for l in (1,2,3) if V[(u,v),l] in model]
                assert not any(all((not (x[u]&x[v]) if l==1 else
                                    bool(x[u]&x[v]) if l==2 else x[u]!=x[v])
                                   for u,v,l in paths)
                               for a in product(P,repeat=len(hubs)) for x in [fixed+list(a)])
                return raw,len(Ts),done,("nonextending disk; not a fractional certificate",paths)
            done+=1
    return raw,len(Ts),done,"all extend"

for name,H,contour,limit in [
    ("edge",{(7,8)},(7,8),12),
    ("path",{(7,8),(8,9)},(7,8,9,8),63),
    ("triangle",{(7,8),(8,9),(7,9)},(7,8,9),55)
]:
    for j,law in enumerate(laws):
        t=monotonic()
        result=experiment(H,contour,law,limit)
        print(name,"AB"[j],"raw collars, symmetry classes, UNSAT classes, result:",
              result,"seconds",round(monotonic()-t,2),flush=True)
```
