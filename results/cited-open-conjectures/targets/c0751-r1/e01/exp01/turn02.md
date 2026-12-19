```python
from collections import defaultdict, Counter
from itertools import combinations
from math import gcd
from time import monotonic
import numpy as np
from pysat.solvers import Solver

def A(k):
    return ([(3*i-1,-1) for i in range(-k,k+2)] +
            [(2*i-1,0) for i in range(-3*k-2,3*k+4) if i != 1] +
            [(3*i+1,1) for i in range(-k-1,k+1)] + [(-1,2)])

def prim(a,b,c):
    g = gcd(gcd(a,b),c)
    if not g: return None
    if (a,b,c)<(0,0,0): g=-g
    return a//g,b//g,c//g

def cross(p,q):
    a,b,c=p; d,e,f=q
    return b*f-c*e,c*d-a*f,a*e-b*d

def search(k,deadline):
    P=sorted((x,y,z) for x,y in A(1) for z,h in A(k) if h==y)
    n=len(P)
    covers=defaultdict(list)
    for i,(x,y,z) in enumerate(P,1):
        covers[0,x,y].append(i); covers[1,z,y].append(i)
    print("A1 x A%d: sites=%d coverage clauses=%d"%(k,n,len(covers)),flush=True)
    s=Solver(name="cadical195",bootstrap_with=covers.values())
    top=n
    gates={}
    def new():
        nonlocal top
        top+=1
        return top
    def gate(xs,op):
        xs=tuple(sorted(xs))
        if len(xs)==1: return xs[0]
        key=op,xs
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
        else:
            s.add_clause([-a,xs[-1]]); s.add_clause([a,-xs[-1]])
    def check(label,budget=6500):
        s.conf_budget(budget)
        r=s.solve_limited()
        print(label, {True:"SAT",False:"UNSAT",None:"budget"}[r],
              "elapsed",round(monotonic()-start,1),flush=True)
        return r
    even(range(1,n+1))
    # A nonempty mask on x=z has m(1,0,-1)=1.
    s.add_clause([i for i,(x,y,z) in enumerate(P,1) if x!=z])
    used=set()
    def plane(u):
        u=prim(*u)
        if u in used: return
        used.add(u)
        a,b,c=u
        levels=defaultdict(list)
        for i,(x,y,z) in enumerate(P,1): levels[a*x+b*y+c*z].append(i)
        ties=[v for v in levels.values() if len(v)>1]
        if sum(1 if len(v)==2 else 1+len(v) for v in ties)<len(levels):
            terms=[]
            for v in ties:
                if len(v)==2: terms.append(gate(v,"and"))
                else: terms.extend(v); terms.append(gate(v,"or"))
        else: terms=[gate(v,"or") for v in levels.values()]
        even(terms)
    for u in [(1,0,-1),(1,100,1),(1,0,1),(1,100,-1)]: plane(u)

    # Count noncollinear triples by plane normal. Keep only the small lists.
    # OR of retention bits expands over F2 into all nonempty subset monomials.
    # Subtracting generic and individual secant contributions leaves exactly
    # the monomials of affine rank 2 in a perpendicular level.
    small={}
    cap=4
    for h,(x,y,z) in enumerate(P):
        for j in range(h):
            X,Y,Z=P[j]; a,b,c=X-x,Y-y,Z-z
            for i in range(j):
                I,J,K=P[i]; d,e,f=I-x,J-y,K-z
                U=b*f-c*e; W=a*e-b*d
                if U==0 or W==0: continue
                u=prim(U,c*d-a*f,W)
                arr=small.setdefault(u,[])
                if arr is not None:
                    if len(arr)==cap: small[u]=None
                    else: arr.append((u[0]*x+u[1]*y+u[2]*z,(i+1,j+1,h+1)))
    eligible=defaultdict(list)
    for u,arr in small.items():
        if arr and len({l for l,_ in arr})==len(arr):
            eligible[len(arr)].append([t for _,t in arr])
    for size in range(1,cap+1):
        for tt in eligible[size]:
            if size==1: s.add_clause([-i for i in tt[0]])
            else: even([gate(v,"and") for v in tt])
        if check(("isolated triples through multiplicity",size,len(eligible[size]))) is False:
            s.delete(); return

    sec=defaultdict(dict)
    for j,(x,y,z) in enumerate(P):
        for i in range(j):
            X,Y,Z=P[i]; d=prim(x-X,y-Y,z-Z)
            l=cross(d,(x,y,z)); D=sec[d]
            D[l]=D.get(l,0)|(1<<i)|(1<<j)
    for d,D in sorted(sec.items(),key=lambda kv:len(kv[1])):
        terms=[]
        for mask in D.values():
            v=tuple(i+1 for i in range(n) if mask>>i&1)
            if len(v)==2: terms.append(gate(v,"and"))
            else: terms.extend(v); terms.append(gate(v,"or"))
        even(terms)
    if check(("all generic tie lines",len(sec))) is False: s.delete(); return
    normals=np.array(sorted(small,key=lambda u:(max(map(abs,u)),u)),dtype=np.int64)
    coords=np.array(P,dtype=np.int64)
    def counts(us,pts):
        val=np.sort(us@pts.T,axis=1)
        return 1+np.count_nonzero(val[:,1:]!=val[:,:-1],axis=1)
    for iteration in range(120):
        if monotonic()>deadline: break
        r=check(("intersection round",iteration,"direct normals",len(used)))
        if r is False: s.delete(); return
        if r is None:
            extra=[tuple(map(int,u)) for u in normals[:3000] if tuple(u) not in used][:40]
            if not extra: break
            for u in extra: plane(u)
            continue
        model=set(s.get_model())
        pts=coords[[i for i in range(n) if i+1 in model]]
        bad=[]
        for j in range(0,len(normals),512):
            ns=normals[j:j+512]
            ms=counts(ns,pts)
            for i in np.flatnonzero(ms%2):
                bad.append((int(ms[i]),tuple(map(int,ns[i]))))
            if len(bad)>=100: break
        if bad:
            chosen=list(dict.fromkeys(u for _,u in bad[:16]+sorted(bad)[:16]))
            print(" mask size",len(pts),"first exact odd (m,u)",bad[0],flush=True)
            assert all(u not in used for u in chosen)
            for u in chosen: plane(u)
        else:
            # Independent verification on the retained set: one generic normal,
            # one generic normal perpendicular to each secant, and every
            # intersection of two projective tie lines, including at infinity.
            Q=[tuple(map(int,p)) for p in pts]
            ds=sorted({prim(*(a-b for a,b in zip(p,q))) for p,q in combinations(Q,2)})
            R=2*max(abs(v) for d in ds for v in d)**2+3
            gen=(1,R,R*R)
            us={gen}|{prim(*cross(d,gen)) for d in ds}
            us.update(prim(*cross(d,e)) for d,e in combinations(ds,2))
            us.discard(None)
            hist=Counter()
            for u in us:
                m=len({sum(v*t for v,t in zip(u,p)) for p in Q})
                hist[m]+=1
                if m%2:
                    print("additional odd",u,m,flush=True)
                    plane(u); break
            else:
                print("ALL EVEN",Q,"full projective table",sorted(hist.items()),flush=True)
                s.delete(); return
    print("unresolved after",len(used),"direct partitions",flush=True)
    s.delete()

start=monotonic()
search(1,start+135)
if monotonic()<start+205:
    search(2,start+273)
```
