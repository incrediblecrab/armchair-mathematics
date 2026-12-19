```python
from collections import defaultdict
from itertools import combinations
from math import gcd
from time import monotonic
from pysat.solvers import Solver

def A(k):
    return ([(3*i-1,-1) for i in range(-k,k+2)]
            + [(2*i-1,0) for i in range(-3*k-2,3*k+4) if i!=1]
            + [(3*i+1,1) for i in range(-k-1,k+1)] + [(-1,2)])

X,Z=A(1),A(5)
S=[(x,y,z) for x,y in X for z,v in Z if y==v]
N=len(S)
F={(axis,p):sorted((s[2-axis],i+1) for i,s in enumerate(S)
                   if (s[axis],s[1])==p)
   for axis,B in ((0,X),(2,Z)) for p in B}
sol=Solver(name="cadical195")
nv=N
def fresh():
    global nv
    nv+=1
    return nv
def clause(*vs): sol.add_clause(vs)
for f in F.values(): clause(*(v for h,v in f))
cache={}
def gate(kind,vs):
    vs=tuple(sorted(set(vs)))
    if len(vs)==1: return vs[0]
    key=(kind,vs)
    if key in cache: return cache[key]
    r=cache[key]=fresh()
    if kind=="or":
        for v in vs: clause(-v,r)
        clause(-r,*vs)
    else:
        for v in vs: clause(-r,v)
        clause(r,*(-v for v in vs))
    return r
def even(vs):
    odd=set()
    for v in vs: odd.symmetric_difference_update((v,))
    a=sorted(odd)
    if not a: return
    if len(a)==1: clause(-a[0]); return
    while len(a)>2:
        x=a.pop(); y=a.pop(); r=fresh()
        clause(x,y,-r); clause(-x,-y,-r); clause(x,-y,r); clause(-x,y,r)
        a.append(r)
    x,y=a
    clause(x,-y); clause(-x,y)
even(range(1,N+1))

# Both shadows: impose all coefficients, including the extreme coefficients.
for ax,B in ((0,X),(2,Z)):
    D=defaultdict(list)
    for p,q in combinations(B,2):
        a,b=q[0]-p[0],q[1]-p[1]
        g=gcd(a,b)
        if b<0 or (b==0 and a<0): p,q,a,b=q,p,-a,-b
        D[a//g,b//g].append((p,q,g))
    for ch in D.values():
        if len(ch)!=2: continue
        (p,q,g),(r,s,t)=ch
        coeff=defaultdict(list)
        for u,v,scale in ((p,q,t),(r,s,g)):
            for h,i in F[ax,u]:
                for H,j in F[ax,v]:
                    coeff[scale*(H-h)].append(gate("and",(i,j)))
        for v in coeff.values(): even(v)

def add_slice(a,c):
    # For this (a,c), each (y,h) is occupied iff some common cell maps
    # to h=ax+cz. All b must give even |{h+by}|. Work relative to the
    # generic b count, so singleton levels do not create long XORs.
    cells=defaultdict(list)
    for i,(x,y,z) in enumerate(S,1):
        cells[y,a*x+c*z].append(i)
    V={p:gate("or",L) for p,L in cells.items()}
    even(V.values())
    meetings=defaultdict(lambda:defaultdict(set))
    for (y,h),(Y,H) in combinations(sorted(V),2):
        if y==Y: continue
        b,d=h-H,Y-y
        g=gcd(b,d); b//=g; d//=g
        level=d*h+b*y
        meetings[b,d][level].update((V[y,h],V[Y,H]))
    for lines in meetings.values():
        losses=[]
        for vs in lines.values():
            # For k occupied points a merged level loses max(k-1,0).
            prev=[]
            for v in sorted(vs):
                if prev: losses.append(gate("and",(gate("or",prev),v)))
                prev.append(v)
        even(losses)
    return len(V),len(meetings)

clock=monotonic()
for a,c in ((1,-1),(1,1),(2,-1),(2,1),(3,-1),(3,1),(1,-2),(1,2),
            (4,-1),(4,1),(5,-1),(5,1),(3,-2),(3,2)):
    levels,bs=add_slice(a,c)
    sol.conf_budget(1800)
    ok=sol.solve_limited()
    print("horizontal form", (a,c),"potential (y,h)",levels,"critical b",bs,
          "vars",nv,"cumulative SAT",ok,"seconds",round(monotonic()-clock,2),flush=True)
    if ok is False: break
    if ok is True:
        sel={v for v in sol.get_model() if 1<=v<=N}
        ss=[S[v-1] for v in sel]
        # Independent exact check of the entire newly added pencil.
        H={(y,a*x+c*z) for x,y,z in ss}
        bd={(0,1)}
        for (y,h),(Y,H1) in combinations(sorted(H),2):
            if y!=Y:
                g=gcd(h-H1,Y-y); bd.add(((h-H1)//g,(Y-y)//g))
        assert not len(H)%2 and all(len({d*h+b*y for y,h in H})%2==0 for b,d in bd)
        print("model size",len(sel),"extreme z endpoints over A1",
              [(min(h for h,v in f if v in sel),max(h for h,v in f if v in sel))
               for f in (F[0,p] for p in X)],flush=True)
    if monotonic()-clock>205: break
sol.delete()
```
