```python
from itertools import combinations, permutations, product
from time import monotonic
from pysat.solvers import Minisat22

# No case manifest: exhaust connected four-hub cores. An edge of length >=4
# can be deleted for Petersen extension; deleting it cannot create a short cycle.
# Disconnected interior components with a fixed rim coloring extend independently.
P = [sum(1 << x for x in t) for t in combinations(range(5), 2)]
LAWS = [(5,41,42,82,84), (9,37,42,82,84)]
D = [(s,r) for s in (1,-1) for r in range(7)]
def edge(a,b):
    return (min(a,b), max(a,b))
def transform(mask,s,r):
    return sum(1 << ((s*i+r)%7) for i in range(7) if mask>>i&1)
def widths(n,k):
    for cuts in combinations(range(n+k-1),k-1):
        p=(-1,)+cuts+(n+k-1,)
        yield tuple(b-a-1 for a,b in zip(p,p[1:]))

def collars(H,contours,law):
    hs=tuple(range(7,11))
    syms=[(s,r) for s,r in D if tuple(sorted(transform(m,s,r) for m in law))==law]
    autos=[dict(zip(hs,p)) for p in permutations(hs)
           if {edge(p[u-7],p[v-7]) for u,v in H}==H]
    # Bit (7*j+i) means a possible spoke from rim i to hub 7+j.
    T=set()
    for c in contours:
        for ws in widths(7,len(c)):
            m=0
            i=0
            for u,w in zip(c,ws):
                for a in range(w+1): m |= 1<<(7*(u-7)+(i+a)%7)
                i+=w
            for r in range(7):
                t=0
                for j in range(4):
                    b=(m>>(7*j))&127
                    t |= (((b<<r)|(b>>(7-r)))&127)<<(7*j)
                T.add(t)
    raw=len(T)
    # A nonextension in a subcollar would also be found in its supercollar,
    # because spokes may all be absent. Discard contained collars exactly.
    inv=[set() for _ in range(28)]
    maximal=[]
    for m in sorted(T,key=int.bit_count,reverse=True):
        bits=[i for i in range(28) if m>>i&1]
        if set.intersection(*(inv[i] for i in bits)): continue
        maximal.append(m)
        for i in bits: inv[i].add(m)
    reps=set()
    for m in maximal:
        vals=[]
        for s,r in syms:
            blocks=[transform((m>>(7*j))&127,s,r) for j in range(4)]
            for a in autos:
                vals.append(sum(b<<(7*(a[7+j]-7)) for j,b in enumerate(blocks)))
        reps.add(min(vals))
    return raw,len(maximal),sorted(reps)

def run(name,small,contours,law,budget):
    start=monotonic()
    H={edge(7+u,7+v) for u,v in small}
    cs=[tuple(7+u for u in c) for c in contours]
    raw,mx,T=collars(H,cs,law)
    R={edge(i,(i+1)%7) for i in range(7)}
    E=sorted(H|{(i,u) for i in range(7) for u in range(7,11)})
    allE=R|set(E)
    V={(e,l):4*i+l for i,e in enumerate(E) for l in (1,2,3,4)}
    fixed=[sum(1<<j for j,m in enumerate(law) if m>>i&1) for i in range(7)]
    with Minisat22() as sat:
        for e in E:
            a,b,c,p=(V[e,l] for l in (1,2,3,4))
            for x,y in combinations((a,b,c),2): sat.add_clause([-x,-y])
            for x in (a,b,c): sat.add_clause([-x,p])
            sat.add_clause([-p,a,b,c])
        for e in H: sat.add_clause([V[e,4]])
        for t in (3,4,5):
            pats=[p for p in product((1,2,3),repeat=t) if sum(p) in (3,5)]
            for vs in combinations(range(11),t):
                for tail in permutations(vs[1:]):
                    if tail[0]>tail[-1]: continue
                    w=(vs[0],)+tail
                    es=[edge(w[i-1],w[i]) for i in range(t)]
                    if all(e in allE for e in es):
                        for pat in pats:
                            if all(e not in R or l==1 for e,l in zip(es,pat)):
                                sat.add_clause([-V[e,l] for e,l in zip(es,pat) if e not in R])
        for ass in product(P,repeat=4):
            x=fixed+list(ass)
            cl=[]
            for e in E:
                u,v=e
                cl.append(V[e,1 if x[u]&x[v] else 2])
                if x[u]==x[v]: cl.append(V[e,3])
            sat.add_clause(cl)
        done=0
        for mask in T:
            assumptions=[-V[(i,7+j),4] for j in range(4) for i in range(7)
                         if not mask>>(7*j+i)&1]
            while monotonic()<start+budget:
                sat.conf_budget(3000)
                ans=sat.solve_limited(assumptions=assumptions)
                if ans is not None: break
            else:
                return raw,mx,len(T),done,"unfinished"
            if ans:
                model=set(sat.get_model())
                paths=[(u,v,l) for u,v in E for l in (1,2,3) if V[(u,v),l] in model]
                assert not any(all((not x[u]&x[v] if l==1 else
                                    bool(x[u]&x[v]) if l==2 else x[u]!=x[v])
                                   for u,v,l in paths)
                               for ass in product(P,repeat=4) for x in [fixed+list(ass)])
                return raw,mx,len(T),done,("blocked integral law ONLY",paths)
            done+=1
        return raw,mx,len(T),done,"all extend"

# Both possible outer-face lengths are included for the paw and diamond.
cases=[
    ("K4",list(combinations(range(4),2)),[(0,1,2)]),
    ("diamond",[(0,1),(1,2),(2,3),(3,0),(0,2)],[(0,1,2,3),(0,1,2)]),
    ("C4",[(0,1),(1,2),(2,3),(3,0)],[(0,1,2,3)]),
    ("paw",[(0,1),(1,2),(2,0),(0,3)],[(0,3,0,1,2),(0,1,2)]),
    ("star",[(0,1),(0,2),(0,3)],[(0,1,0,2,0,3)]),
    ("P4",[(0,1),(1,2),(2,3)],[(0,1,2,3,2,1)])]
for law,label in zip(LAWS,"AB"):
    for name,H,cs in cases:
        t=monotonic()
        print(label,name,"raw / maximal / symmetry classes / UNSAT / outcome:",
              run(name,H,cs,law,22),"sec",round(monotonic()-t,2),flush=True)
```
