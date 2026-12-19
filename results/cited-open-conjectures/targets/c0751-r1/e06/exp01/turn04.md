```python
from collections import defaultdict, Counter
from itertools import combinations
from math import gcd
from time import monotonic
import numpy as np
from pysat.solvers import Solver

def A(k):
    return ([(3*i-1,-1) for i in range(-k,k+2)]
            + [(2*i-1,0) for i in range(-3*k-2,3*k+4) if i!=1]
            + [(3*i+1,1) for i in range(-k-1,k+1)] + [(-1,2)])

X,Z=A(1),A(5)
S=[(x,y,z) for x,y in X for z,v in Z if y==v]
N=len(S)
P=np.array(S,dtype=np.int64)
F={(axis,p):sorted((s[2-axis],i+1) for i,s in enumerate(S)
                   if (s[axis],s[1])==p)
   for axis,B in ((0,X),(2,Z)) for p in B}
sol=Solver(name="cadical195")
for f in F.values(): sol.add_clause([v for h,v in f])
clock=monotonic()
J,K=np.triu_indices(N,1)
tot=Counter()
owner={}
for i in range(N-2):
    start=int(np.searchsorted(J,i+1))
    a,b,c=np.cross(P[J[start:]]-P[i],P[K[start:]]-P[i]).T
    ix=np.flatnonzero((a!=0)&(c!=0))
    a,b,c=a[ix],b[ix],c[ix]
    g=np.gcd(np.gcd(abs(a),abs(b)),abs(c))*np.sign(a)
    a,b,c=a//g,b//g,c//g
    assert np.all((abs(b)<4096)&(abs(c)<128))
    keys=(a*8192+b+4096)*256+c+128
    perm=keys.argsort()
    val,first,num=np.unique(keys[perm],return_index=True,return_counts=True)
    for h,at,n in zip(val.tolist(),first.tolist(),num.tolist()):
        old=tot[h]
        tot[h]=old+n
        if old+n<=2:
            q=owner.setdefault(h,[])
            for t in range(at,at+n):
                k=ix[perm[t]]+start
                q.append((i+1,int(J[k])+1,int(K[k])+1))
        elif old<=2:
            owner.pop(h,None)
singles=pairs=0
for q in owner.values():
    if len(q)==1:
        sol.add_clause([-v for v in q[0]])
        singles+=1
    else:
        # A plane with four points, not all collinear, contributes >=3
        # noncollinear triangles. Thus these are on separate levels.
        for a,b in (q,q[::-1]):
            for v in b: sol.add_clause([-u for u in a]+[v])
        pairs+=1
print("singleton / paired triangle-normal constraints:",singles,pairs,
      "seconds",round(monotonic()-clock,2),flush=True)

nv=N
def fresh():
    global nv
    nv+=1
    return nv
def even(vs):
    vs=list(vs)
    if not vs: return
    a=vs[0]
    for b in vs[1:-1]:
        t=fresh()
        for cl in ((a,b,-t),(-a,-b,-t),(a,-b,t),(-a,b,t)): sol.add_clause(cl)
        a=t
    if len(vs)==1: sol.add_clause([-a])
    else:
        b=vs[-1]
        sol.add_clause([-a,b]); sol.add_clause([a,-b])
even(range(1,N+1))
def times(a,b):
    key=tuple(sorted((a,b)))
    if key not in prod:
        p=prod[key]=fresh()
        for cl in ((-a,-b,p),(a,-p),(b,-p)): sol.add_clause(cl)
    return prod[key]
prod={}
def twice(B):
    D=defaultdict(list)
    for p,q in combinations(B,2):
        a,b=q[0]-p[0],q[1]-p[1]
        g=gcd(a,b)
        if b<0 or (b==0 and a<0): p,q,a,b=q,p,-a,-b
        D[a//g,b//g].append((p,q,g))
    return [(d,*t) for d,t in D.items() if len(t)==2]
ext={}
def ends(ax,p):
    if (ax,p) not in ext:
        res=[]
        for seq in (F[ax,p],F[ax,p][::-1]):
            seen=[]; es=[]
            for h,v in seq:
                e=fresh()
                sol.add_clause([-e,v])
                for u in seen: sol.add_clause([-e,-u])
                sol.add_clause([e,-v]+seen)
                es.append((h,e)); seen.append(v)
            sol.add_clause([e for h,e in es])
            res.append(es)
        ext[ax,p]=res
    return ext[ax,p]

ne=nc=0
for ax,B in ((0,X),(2,Z)):
    for _,(p,q,g),(r,s,t) in twice(B):
        for lo in (0,1):
            delta={}
            for scale,u,v in ((t,p,q),(g,r,s)):
                for h,e in ends(ax,u)[lo]:
                    for H,E in ends(ax,v)[1-lo]:
                        k=scale*(H-h)
                        if k not in delta: delta[k]=fresh()
                        sol.add_clause([-e,-E,delta[k]])
            prev=None
            for v in delta.values():
                new=fresh(); sol.add_clause([-v,new])
                if prev is not None:
                    sol.add_clause([-prev,new]); sol.add_clause([-prev,-v])
                prev=new
            ne+=1
        eq=defaultdict(set)
        for scale,u,v in ((t,p,q),(g,r,s)):
            for h,a in F[ax,u]:
                for H,b in F[ax,v]:
                    eq[scale*(H-h)].symmetric_difference_update((times(a,b),))
        for k in sorted(eq):
            if eq[k]: even(eq[k]); nc+=1
print("extreme equations / nonempty coefficient equations / distinct products:",
      ne,nc,len(prod),"vars",nv,"seconds",round(monotonic()-clock,2),flush=True)
sol.conf_budget(30000)
ok=sol.solve_limited()
print("result",ok,"stats",sol.accum_stats(),"seconds",round(monotonic()-clock,2),flush=True)
if ok:
    sel={i for i in sol.get_model() if 1<=i<=N}
    print("sample fiber masks (hex, lowest allowed height first, x in paper order):",
          [format(sum(1<<j for j,(h,v) in enumerate(F[0,p]) if v in sel),'x') for p in X])
sol.delete()
```
