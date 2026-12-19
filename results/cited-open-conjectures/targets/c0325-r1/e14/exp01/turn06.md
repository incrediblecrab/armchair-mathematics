```python
from itertools import combinations, permutations
from collections import Counter
from time import monotonic
from pysat.solvers import Solver

def supports(g,t):
    groups=[]; i=0
    for n in map(int,g):
        groups.append(frozenset(range(i,i+n))); i+=n
    S=[frozenset(map(int,s)) for s in t.split()]
    return groups,S+[frozenset(e) for e in combinations(range(8),2)
                     if not any(set(e)<=l for l in groups+S)]

def sweep(G,S,i,j,order):
    # G[0] and p are at infinity. Every blue is finite by independence.
    dirs=(8,)+tuple(order); m=len(dirs)
    reds=list(sorted(set(range(8))-G[0]))
    owned=[(i,j)]+[(s,) for s in range(12) if s not in (i,j)]
    supp=[frozenset.union(*(S[s] for s in K)) for K in owned]
    blue=list(range(9,20)); pts=reds+blue
    C=[]; nv=0
    def var():
        nonlocal nv
        nv+=1; return nv
    def exactly(V):
        C.append(V)
        C.extend([-x,-y] for x,y in combinations(V,2))
    def eq_if(x,a,b):
        if a==b:return
        guard=[] if x is None else [-x]
        C.append(guard+[-a,b]); C.append(guard+[a,-b])
    def choose(a,b,h): return lab.get((min(a,b),max(a,b),h))
    lab={}
    for a,b in combinations(blue,2):
        vs=[]
        for h in sorted(set(range(9))-supp[a-9]-supp[b-9]):
            x=lab[a,b,h]=var();vs.append(x)
        exactly(vs)
    for a,b,c in combinations(blue,3):
        for h in set(range(9))-supp[a-9]-supp[b-9]-supp[c-9]:
            x,y,z=choose(a,b,h),choose(a,c,h),choose(b,c,h)
            C.extend(([-x,-y,z],[-x,-z,y],[-y,-z,x]))
    for h in range(8):
        C.append([v for (*_,k),v in lab.items() if k==h])
        for a in blue:
            C.extend([-v for v in group] for group in combinations(
                [choose(a,b,h) for b in blue if b>a and choose(a,b,h)],5))
    # 2m bins alternate specified directions and open gaps, in projective order.
    # F[k] means the pair has reversed by the end of bin k.
    # O[k] is the actual pair order; at every cut it must be transitive.
    yes=var(); C.append([yes])
    F={}; O={}
    for a,b in combinations(pts,2):
        key=a,b
        f=F[key]=[-yes]+[var() for _ in range(2*m-1)]+[yes]
        C.extend([-x,y] for x,y in zip(f,f[1:]))
        ini=var(); obs=O[key]=[ini]+[var() for _ in f[1:-1]]+[-ini]
        for x,y in zip(f[1:-1],obs[1:-1]):
            C.extend(([x,-ini,y],[x,ini,-y],[-x,-ini,-y],[-x,ini,y]))
        for k,h in enumerate(dirs):
            x,y=f[2*k:2*k+2]
            if a>=9:
                v=choose(a,b,h)
                if v: C.extend(([-v,-x],[-v,y],[v,x,-y]))
                else:C.append([x,-y])
            else:
                if b<9:
                    tie=(any(a in g and b in g for g in G) if h==8 else
                         any({a,b,h}<=s for s in S))
                else:
                    tie=h!=8 and any({a,h}<=S[s] for s in owned[b-9])
                if tie:C.extend(([-x],[y]))
                else:C.append([x,-y])
    for a,b,c in combinations(pts,3):
        e=(a,b),(a,c),(b,c)
        for x,y,z in zip(*(O[k][:-1] for k in e)):
            C.extend(([-x,-z,y],[x,z,-y]))
        # All three pairs of a collinear triple reverse at the same direction.
        if a>=9:continue  # already propagated through their common owner
        if b>=9:
            cond=choose(b,c,a)
            if cond is None:continue
        elif c>=9:
            if not any({a,b}<=S[s] for s in owned[c-9]):continue
            cond=None
        else:
            if not any({a,b,c}<=s for s in S+G):continue
            cond=None
        for x,y,z in zip(*(F[k][1:-1] for k in e)):
            eq_if(cond,x,y);eq_if(cond,x,z)
    # Reverse all projections together to fix one comparison.
    C.append([O[pts[0],pts[1]][0]])
    return C

G,S=supports("62","")
# Fix all infinity directions in cyclic order p,0,...,5,
# and vary q. Interchanging the two finite reds is a symmetry.
start=monotonic()
for x,y in combinations(range(6),2):
    if (x,y)>(5-y,5-x):continue
    i=S.index(frozenset((x,6)));j=S.index(frozenset((y,7)))
    C=sweep(G,S,i,j,range(6))
    with Solver(name='cadical195',bootstrap_with=C) as ss:
        ss.conf_budget(180000)
        ok=ss.solve_limited()
        print("six-two",x,y,"abstract sweep",ok,"conflicts",ss.accum_stats()['conflicts'],
              "clauses",len(C),"elapsed",round(monotonic()-start,1),flush=True)
    if monotonic()-start>225:break
```
