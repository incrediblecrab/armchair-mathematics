```python
from collections import defaultdict, Counter
from itertools import combinations
from math import gcd
from time import monotonic
import numpy as np
from pysat.solvers import Solver

def A(k):
    return ([(3*i-1,-1) for i in range(-k,k+2)] +
            [(2*i-1,0) for i in range(-3*k-2,3*k+4) if i!=1] +
            [(3*i+1,1) for i in range(-k-1,k+1)] + [(-1,2)])

def test(k, deadline):
    P=sorted((x,y,z) for x,y in A(1) for z,h in A(k) if y==h)
    n=len(P)
    covers=defaultdict(list)
    for i,(x,y,z) in enumerate(P,1):
        covers[0,x,y].append(i); covers[1,z,y].append(i)
    print("k",k,"sites",n,"shadow clauses",len(covers),flush=True)
    s=Solver(name="cadical195",bootstrap_with=covers.values())
    top=n; gates={}
    def new():
        nonlocal top
        top+=1
        return top
    def gate(xs,op):
        xs=tuple(xs)
        if len(xs)==1: return xs[0]
        key=(op,xs)
        if key not in gates:
            t=gates[key]=new()
            if op=="and":
                for x in xs: s.add_clause([-t,x])
                s.add_clause([t]+[-x for x in xs])
            else:
                for x in xs: s.add_clause([t,-x])
                s.add_clause([-t]+list(xs))
        return gates[key]
    def even(xs):
        xs=sorted(v for v,f in Counter(xs).items() if f%2)
        if not xs: return
        a=xs[0]
        for b in xs[1:-1]:
            t=new()
            for c in ([-a,-b,-t],[a,b,-t],[a,-b,t],[-a,b,t]): s.add_clause(c)
            a=t
        if len(xs)==1: s.add_clause([-a])
        else: s.add_clause([-a,xs[-1]]); s.add_clause([a,-xs[-1]])
    def check(label,budget):
        s.conf_budget(budget)
        r=s.solve_limited()
        print(label, {False:"UNSAT",True:"SAT",None:"budget"}[r],
              "size "+str(sum(0<v<=n for v in s.get_model())) if r else "",
              "t",round(monotonic()-start,1),flush=True)
        return r
    def bits(mask):
        while mask:
            t=mask&-mask
            yield t.bit_length()
            mask^=t
    def plane(u):
        a,b,c=u; levels=defaultdict(list)
        for i,(x,y,z) in enumerate(P,1): levels[a*x+b*y+c*z].append(i)
        even([gate(v,"or") for v in levels.values()])
    even(range(1,n+1))
    # The covered diagonal is planar, with exactly one (1,0,-1) level.
    # For k=1, test whether anything besides that diagonal is line-all-even.
    s.add_clause([i for i,(x,y,z) in enumerate(P,1) if x!=z])

    sec=defaultdict(dict)
    for j,(x,y,z) in enumerate(P):
        for i in range(j):
            X,Y,Z=P[i]; a,b,c=x-X,y-Y,z-Z
            g=gcd(gcd(a,b),c); a//=g; b//=g; c//=g
            line=(b*z-c*y,c*x-a*z,a*y-b*x)
            D=sec[a,b,c]; D[line]=D.get(line,0)|(1<<i)|(1<<j)
    groups=defaultdict(list)
    for D in sec.values():
        groups[sum(B.bit_count()-1 for B in D.values())].append(D)
    for lower,upper in [(0,2),(2,8),(8,n)]:
        for l in sorted(groups):
            if not lower<l<=upper: continue
            for D in groups[l]:
                terms=[]
                for B in D.values():
                    vs=tuple(bits(B))
                    if len(vs)==2: terms.append(gate(vs,"and"))
                    else: terms.extend(vs); terms.append(gate(vs,"or"))
                even(terms)
        r=check(("generic secant cuts, level loss <=",upper,
                 "directions",sum(len(v) for t,v in groups.items() if t<=upper)),1800)
        if r is False: s.delete(); return
    for u in [(1,0,-1),(1,1000,1),(1,0,1),(1,1000,-1)]:
        plane(u)
    if check("plus four direct normals",2600) is False: s.delete(); return
    del sec,groups
    if monotonic()>deadline: s.delete(); return

    # Count normalized oblique triple normals, then recover the rarest ones.
    # Remove collinear triples and u_x*u_z=0 before counting. Integer keys
    # are collision-free by the displayed two-by-two minor bounds.
    Q=np.asarray(P,dtype=np.int64)
    X,Y,Z=np.ptp(Q,axis=0).tolist()
    B=2*X*Z; C=2*X*Y
    jj,ii=np.tril_indices(n,-1)
    def triangles(h):
        end=h*(h-1)//2; i=ii[:end]; j=jj[:end]
        V=Q[:h]-Q[h]
        ax,ay,az=V.T
        U=ay[i]*az[j]-az[i]*ay[j]; W=ax[i]*ay[j]-ay[i]*ax[j]
        ok=(U!=0)&(W!=0)
        i=i[ok];j=j[ok];U=U[ok];W=W[ok]
        Vv=az[i]*ax[j]-ax[i]*az[j]
        g=np.gcd(np.gcd(U,Vv),W)*np.sign(U)
        key=((U//g)*(2*B+1)+(Vv//g+B))*(2*C+1)+(W//g+C)
        return key,i,j
    keys=[]; cnt=[]
    for h in range(2,n):
        v=np.unique(triangles(h)[0],return_counts=True)
        keys.append(v[0]);cnt.append(v[1])
    uk,inv=np.unique(np.concatenate(keys),return_inverse=True)
    freq=np.zeros(len(uk),dtype=np.int64)
    np.add.at(freq,inv,np.concatenate(cnt))
    rare=uk[freq<=3]
    del keys,cnt,inv
    print("oblique triangle normals",len(uk),"multiplicities 1/2/3",
          [int(np.count_nonzero(freq==t)) for t in (1,2,3)],flush=True)
    rec=defaultdict(list)
    for h in range(2,n):
        key,i,j=triangles(h)
        hit=np.isin(key,rare,assume_unique=False,kind='sort')
        for u,a,b in zip(key[hit].tolist(),i[hit].tolist(),j[hit].tolist()):
            rec[u].append((a+1,b+1,h+1))
    for size in (1,2,3):
        added=0
        for key,T in rec.items():
            if len(T)!=size: continue
            if size>1:
                r,w=divmod(key,2*C+1); a,b=divmod(r,2*B+1)
                b-=B; w-=C
                if len({a*P[i-1][0]+b*P[i-1][1]+w*P[i-1][2] for i,j,h in T})!=size:
                    continue
            if size==1: s.add_clause([-v for v in T[0]])
            else: even([gate(t,"and") for t in T])
            added+=1
        if check(("plus isolated triples of multiplicity",size,"added",added),7000) is False:
            s.delete(); return
        if monotonic()>deadline: break
    if monotonic()<deadline:
        # Exact projection cuts chosen from low-complexity plane normals of
        # the grid, using actual odd masks whenever the solver supplies one.
        ns=[]
        for a in range(1,12):
            for c in range(-9,10):
                for b in range(-6*k-12,6*k+13):
                    if c and gcd(gcd(a,b),c)==1: ns.append((a,b,c))
        ns.sort(key=lambda u:(max(map(abs,u)),sum(map(abs,u)),u))
        us=np.asarray(ns,dtype=np.int64); used=set()
        for it in range(30):
            if monotonic()>deadline: break
            r=check(("direct refinements",it),4500)
            if r is False: s.delete(); return
            if r:
                model=set(s.get_model())
                pts=Q[[j for j in range(n) if j+1 in model]]
                targets=[]
                for off in range(0,len(us),192):
                    seg=us[off:off+192]
                    val=np.sort(seg@pts.T,axis=1)
                    m=1+np.count_nonzero(val[:,1:]!=val[:,:-1],axis=1)
                    targets.extend(off+int(j) for j in np.flatnonzero(m%2))
                    if len(targets)>=32:break
                if not targets:
                    print("no odd normal in bounded refinement list; not a certificate",flush=True)
                    break
            else:
                targets=[j for j in range(len(ns)) if j not in used]
            for j in targets[:32]:
                assert j not in used
                used.add(j); plane(ns[j])
    print("unresolved k",k,flush=True)
    s.delete()

start=monotonic()
for k in (1,2,3,4,5,6,8):
    if monotonic()-start>228: break
    test(k,min(start+273,monotonic()+44))
```
