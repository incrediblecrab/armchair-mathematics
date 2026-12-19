```python
from collections import Counter, defaultdict
from itertools import combinations
from math import gcd
from time import monotonic
from pysat.solvers import Solver

def A(k):
    return ([(3*i-1,-1) for i in range(-k,k+2)] +
            [(2*i-1,0) for i in range(-3*k-2,3*k+4) if i!=1] +
            [(3*i+1,1) for i in range(-k-1,k+1)] + [(-1,2)])

def test(k,limit):
    P=sorted((x,y,z) for x,y in A(1) for z,h in A(k) if y==h)
    n=len(P)
    covers=defaultdict(list)
    for i,(x,y,z) in enumerate(P,1):
        covers[0,y,x].append(i); covers[1,y,z].append(i)
    s=Solver(name="cadical195",bootstrap_with=covers.values())
    top=n
    gates={}
    fixed=covers[0,2,-1][0]
    def fresh():
        nonlocal top
        top+=1
        return top
    def gate(xs,op):
        xs=tuple(sorted(xs))
        if len(xs)==1: return xs[0]
        if fixed in xs:
            if op=="or": return fixed
            return gate([v for v in xs if v!=fixed],op)
        key=op,xs
        if key not in gates:
            t=gates[key]=fresh()
            if op=="and":
                for x in xs: s.add_clause([-t,x])
                s.add_clause([t]+[-x for x in xs])
            else:
                for x in xs: s.add_clause([t,-x])
                s.add_clause([-t]+list(xs))
        return gates[key]
    def even(xs):
        xs=[v for v,f in sorted(Counter(xs).items()) if f%2]
        if not xs: return
        sign=-1 if fixed in xs else 1
        if sign==-1: xs.remove(fixed)
        if not xs:
            if sign==-1: s.add_clause([])
            return
        a=xs[0]
        for b in xs[1:-1]:
            t=fresh()
            for c in ([-a,-b,-t],[a,b,-t],[a,-b,t],[-a,b,t]): s.add_clause(c)
            a=t
        if len(xs)==1: s.add_clause([-sign*a])
        else: s.add_clause([-a,sign*xs[-1]]); s.add_clause([a,-sign*xs[-1]])
    def loss(v):
        if len(v)==2: return [gate(v,"and")]
        return list(v)+[gate(v,"or")]
    def solve(label,conf,ass=()):
        s.conf_budget(conf)
        r=s.solve_limited(assumptions=list(ass))
        print(k,label,{False:"UNSAT",True:"SAT",None:"budget"}[r],
              "t",round(monotonic()-start,1),flush=True)
        return r
    def direct(u):
        a,b,c=u; blocks=defaultdict(list)
        for i,(x,y,z) in enumerate(P,1): blocks[a*x+b*y+c*z].append(i)
        even([gate(v,"or") for v in blocks.values()])

    even(range(1,n+1))
    direct((1,0,-1))
    direct((1,1000,1))
    sec=defaultdict(dict)
    for j,(x,y,z) in enumerate(P):
        for i in range(j):
            X,Y,Z=P[i]; a,b,c=x-X,y-Y,z-Z
            g=gcd(gcd(a,b),c); a//=g; b//=g; c//=g
            D=sec[a,b,c]; h=b*z-c*y,c*x-a*z,a*y-b*x
            D[h]=D.get(h,0)|(1<<i)|(1<<j)
    def bits(B):
        while B:
            v=B&-B; yield v.bit_length(); B-=v
    for D in sorted(sec.values(),key=lambda d:sum(v.bit_count()-1 for v in d.values())):
        E=[]
        for B in D.values(): E.extend(loss(tuple(bits(B))))
        even(E)
    del sec
    if solve("generic tie lines + two direct counts",2500) is False:
        s.delete();return

    # For each (a,c) project to the four rows (a*x+c*z,y).
    # Sharing the row-level ORs lets us add EVERY partition in this
    # one-parameter pencil, not just small integer b. At a critical b,
    # its level count differs from the generic count precisely by the
    # losses in merged row bins. Multiplication of b by 6 clears all
    # possible denominators.
    def pencil(a,c):
        rows=defaultdict(list)
        for i,(x,y,z) in enumerate(P,1): rows[y,a*x+c*z].append(i)
        bins={key:gate(v,"or") for key,v in rows.items()}
        even(bins.values())
        R={h:[(w,v) for (y,w),v in bins.items() if y==h] for h in (-1,0,1,2)}
        events=defaultdict(dict)
        for y,h in combinations(R,2):
            for w,i in R[y]:
                for z,j in R[h]:
                    b=(w-z)*(6//(h-y))
                    val=6*w+b*y
                    d=events[b]
                    if val in d: d[val].update((i,j))
                    else: d[val]={i,j}
        for d in events.values():
            E=[]
            for v in d.values(): E.extend(loss(sorted(v)))
            even(E)
        return len(events)+1

    # Extra constraints at the exterior of each *footprint* secant direction:
    # the maximum lifted slope (and likewise the minimum) must not be
    # uniquely attained. Encode this with prefix/suffix extrema. Even when
    # many pairs have a direction, an unmatched extremal pair implies an
    # explicit odd count |S|-1 at a generic perpendicular normal.
    def extrema(which):
        C=defaultdict(list)
        for i,(x,y,z) in enumerate(P,1):
            C[(x,y) if which==0 else (z,y)].append((z if which==0 else x,i))
        ds=defaultdict(list)
        for p,q in combinations(sorted(C),2):
            a,b=q[0]-p[0],q[1]-p[1]; g=gcd(a,b)
            ds[a//g,b//g].append((p,q,g))
        cnt=0
        for pairs in ds.values():
            if len(pairs)!=2: continue
            (p,q,g),(r,t,h)=pairs
            # From the two extremal equalities separately, the two
            # maximum slopes' threshold predicates must be identical.
            # Encode possible extrema by the first/last retained site.
            def endpoints(p,low):
                col=sorted(C[p],reverse=not low)
                res=[]
                for j,(v,i) in enumerate(col):
                    if j==0: u=i
                    else:
                        pref=gate([w for _,w in col[:j]],"or");u=fresh()
                        s.add_clause([-u,i]);s.add_clause([-u,-pref])
                        s.add_clause([u,-i,pref])
                    res.append((v,u))
                return res
            for low in (False,True):
                T=[]
                for f,l,scale in ((p,q,h),(r,t,g)):
                    by=defaultdict(list)
                    for x,i in endpoints(f,low):
                        for z,j in endpoints(l,not low):
                            by[scale*(z-x)].append(gate([i,j],"and"))
                    T.append({d:gate(v,"or") for d,v in by.items()})
                for d in T[0].keys()|T[1].keys():
                    even([U[d] for U in T if d in U])
                    cnt+=1
        return cnt
    # First use the footprint with short fibers, then the 20-site footprint.
    cnt=extrema(1)
    if solve(("plus exact extrema, yz",cnt),2500) is False:
        s.delete();return
    cnt=extrema(0)
    if solve(("plus exact extrema, xy",cnt),3500) is False:
        s.delete();return

    pencils=0
    for batch in [[(1,1),(1,-1)],[(2,1),(2,-1),(1,2),(1,-2)],
                  [(3,1),(3,-1),(3,2),(3,-2)]]:
        for a,c in batch: pencils+=pencil(a,c)
        if solve(("plus full pencil partitions",pencils),4000) is False:
            s.delete();return
        if monotonic()>limit: break

    # Exhaustive disjoint split: fix the first selected x in one required
    # extremal yz fiber; if needed split on the opposite fiber as well.
    zs=[z for _,y,z in P if y==-1]
    fibers=[covers[1,-1,min(zs)],covers[1,-1,max(zs)]]
    branches=[()]
    for col in fibers:
        nxt=[]
        for a in branches:
            for j,i in enumerate(col):
                if monotonic()>limit:
                    print(k,"incomplete case split",flush=True);s.delete();return
                t=a+tuple(-v for v in col[:j])+(i,)
                r=solve(("branch",t),5000,t)
                if r is False: s.add_clause([-v for v in t])
                else: nxt.append(t)
        branches=nxt
        if not branches:
            print(k,"EXCLUDED by exhaustive branches",flush=True);s.delete();return
    print(k,"unresolved branches",len(branches),flush=True)
    s.delete()

start=monotonic()
for k in (5,8,7,9,10,11,12):
    if monotonic()-start>242: break
    test(k,min(start+270,monotonic()+47))
```
