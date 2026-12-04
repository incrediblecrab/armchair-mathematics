```python
from itertools import combinations
from collections import Counter
from time import monotonic
from pysat.solvers import Solver
from pysat.formula import IDPool

# Test the saturated blue pencil k=7 for b=8,9,10. Send its dual
# line L to infinity. Each exterior blue E has <=7 projective blue
# secants, hence exactly the seven joining E to the anchors on L.
# It has <=6 finite blue crossings in the original decone, so exactly
# one of the seven contains h. Thus h cannot lie on L, and L has one
# red point z. Call z's direction horizontal. The six remaining
# anchor rays contain six distinct finite reds. Since E is unsafe,
# the other two reds (one is z) lie together on a secant through E.
# Thus every E has a horizontal partner R. No two E have equal
# heights, nor can E have h's height. Every other finite red must
# share h's row, since its horizontal secant with z needs h or E.
#
# There are m=b-7 rows (E,R), and one row containing h and 7-m reds.
# Every nonhorizontal E-red and E-h secant has a marked slope, and
# E sees all seven slopes exactly once among h and the off-row reds.
# Every nonhorizontal red-red secant is marked or passes through h:
# no E can witness an unmarked one. Every marked slope must occur
# on a finite red-red pair for its blue point at infinity to be unsafe.

def problem(m,hlevel,hpos):
    s=7-m
    red=list(range(7))
    blue=list(range(8,8+m))
    pts=list(range(8+m))
    h=7
    core=red[:s]
    coreorder=core[:hpos]+[h]+core[hpos:]
    lev={i:hlevel for i in coreorder}
    for l,r,e in zip([i for i in range(m+1) if i!=hlevel],red[s:],blue):
        lev[r]=lev[e]=l
    pool=IDPool()
    c=[]
    def amo(v):
        c.extend([[-x,-y] for x,y in combinations(v,2)])
    def one(v):
        c.append(v); amo(v)
    def pair(i,j): return tuple(sorted((i,j)))
    reg=range(1,14,2)
    gap=range(0,15,2)
    P=list(combinations(pts,2))
    slot={}
    order={}
    for i,j in P:
        if lev[i]==lev[j]:
            u=pool.id()
            if lev[i]==hlevel:
                c.append([u if coreorder.index(i)<coreorder.index(j) else -u])
            order[i,j]=[u]*14
            continue
        x=[pool.id() for _ in range(15)]
        slot[i,j]=x
        one(x)
        if i==h or j==h:
            allowed=reg if i in blue or j in blue else gap
        elif i in blue or j in blue or i in core or j in core:
            allowed=reg
        else:
            allowed=range(15)
        c.extend([[-u] for d,u in enumerate(x) if d not in allowed])
        v=[pool.id() for _ in range(14)]
        for d in range(14):
            if d: c.extend(([-v[d],v[d-1]],[-v[d-1],x[d],v[d]],[-x[d],-v[d]]))
            else: c.extend(([-x[0],-v[0]],[x[0],v[0]]))
        c.extend(([-v[-1],x[-1]],[v[-1],-x[-1]]))
        order[i,j]=v if lev[i]<lev[j] else [-z for z in v]
    for i,j,k in combinations(pts,3):
        pp=((i,j),(j,k),(i,k))
        for u,v,w in set(zip(*(order[p] for p in pp))):
            c.extend(([-u,-v,w],[u,v,-w]))
        # Equality of projected intercepts at a marked slope is
        # transitive, including the case of two points in the same row
        # (their distinct parallel projection trajectories never meet).
        for d in reg:
            x=[slot[p][d] if p in slot else None for p in pp]
            for a in range(3):
                u,v=x[(a+1)%3],x[(a+2)%3]
                if u and v: c.append([-u,-v]+([x[a]] if x[a] else []))
    for e in blue:
        for d in reg:
            one([slot[pair(e,i)][d] for i in red+[h] if lev[i]!=lev[e]])
    for d in reg:
        c.append([slot[i,j][d] for i,j in combinations(red,2) if (i,j) in slot])
    for i,j in combinations(red[s:],2):
        for d in gap:
            c.extend(([-slot[i,j][d],slot[pair(i,h)][d]],
                      [-slot[i,j][d],slot[pair(j,h)][d]]))
    return c,slot

start=monotonic()
for m in (1,2,3):
    s=7-m
    hist=Counter()
    for hl in range(m//2+1):
        for hp in range(s//2+1):
            # Independent coordinate reflections put the h-row and h's
            # within-row position in these two half ranges.
            c,x=problem(m,hl,hp)
            with Solver(name='cadical195',bootstrap_with=c) as solver:
                solver.conf_budget(180000)
                res=solver.solve_limited()
                hist[str(res)]+=1
                if res:
                    model=set(solver.get_model())
                    groups=[tuple(p for p,r in x.items() if r[d] in model) for d in range(1,14,2)]
                    print("surviving sampled projection orders b,hlevel,hpos",7+m,hl,hp,groups,flush=True)
    print("b",7+m,"maximal blue 7-pencil, row-order SAT",dict(hist),
          "elapsed",round(monotonic()-start,1),flush=True)
```
