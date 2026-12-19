```python
from itertools import combinations, permutations
from collections import Counter
from time import monotonic
from math import comb
from pysat.solvers import Solver

def parts(n,h):
    if not n:
        yield ()
    for k in range(min(n,h),0,-1):
        for t in parts(n-k,k):
            yield (k,)+t

def profiles(a,b):
    for A in parts(a,b-2):
        if len(A)<2: continue
        P=sum(i*j for i,j in combinations(A,2))
        if P<b: continue
        for B in parts(b,a-2):
            if len(B)<2 or (a==b and A>B): continue
            Q=sum(i*j for i,j in combinations(B,2))
            if Q<a: continue
            if (2*P if len(A)==2 else 2*b)+(2*Q if len(B)==2 else 2*a)>a*b: continue
            yield A,B

# One SAT instance handles every cyclic order of the pencil classes.
# It also handles all within-class orders because points inside a class
# have no preassigned labels. Only conditions necessary over R are imposed.
def test(A,B,budget):
    sz=A+B; a=sum(A); n=sum(sz); d=len(sz)
    col=[h for h,k in enumerate(sz) for _ in range(k)]
    nv=1; clauses=[[1]]
    def var():
        nonlocal nv
        nv+=1
        return nv
    def add(*xs):
        if 1 in xs: return
        s=set(xs)-{-1}
        if not any(-x in s for x in s): clauses.append(list(s))
    before={}
    for i,j in combinations(range(d),2):
        # A projective cut can put the first red class first. Identical
        # classes of one color can then be named in increasing x-order.
        f=1 if i==0 or (sz[i]==sz[j] and (i<len(A))==(j<len(A))) else var()
        before[i,j]=f; before[j,i]=-f
    for i,j,k in combinations(range(d),3):
        add(-before[i,j],-before[j,k],before[i,k])
        add(before[i,j],before[j,k],-before[i,k])
    bet={}
    for h in range(d):
        for j,k in combinations((i for i in range(d) if i!=h),2):
            u,v=before[h,j],before[h,k]
            if u==v: w=-1
            elif u==-v: w=1
            elif abs(u)==1: w=-v if u==1 else v
            elif abs(v)==1: w=-u if v==1 else u
            else:
                w=var()
                add(-u,-v,-w); add(u,v,-w); add(-u,v,w); add(u,-v,w)
            bet[h,j,k]=w
    # A triple's sign at pivot i compares slopes to j and k, with
    # a sign flip exactly when i lies between their columns.
    lt={}; tie={}; zvar={}
    for t in combinations(range(n),3):
        i,j,k=t
        cs={col[i],col[j],col[k]}
        if len(cs)<3:
            if len(cs)==2:
                for h,u,v in ((i,j,k),(j,i,k),(k,i,j)):
                    if col[u]==col[v]:
                        # u<v in both the label order and the ordinate order.
                        lt[h,u,v]=before[col[h],col[u]]
                        lt[h,v,u]=-lt[h,u,v]
            continue
        z=var(); pos=var(); neg=var(); zvar[t]=z
        add(z,pos,neg); add(-z,-pos); add(-z,-neg); add(-pos,-neg)
        for h,u,v,U,V in ((i,j,k,pos,neg),(j,i,k,neg,pos),(k,i,j,pos,neg)):
            b=bet[col[h],*sorted((col[u],col[v]))]
            if b in (-1,1):
                f,g=(U,V) if b==-1 else (V,U)
            else:
                f,g=var(),var()
                for cond,l,r in ((-b,U,V),(b,V,U)):
                    add(-cond,-f,l); add(-cond,f,-l)
                    add(-cond,-g,r); add(-cond,g,-r)
            lt[h,u,v]=f; lt[h,v,u]=g
    ctr=[[] for _ in range(n)]
    for i,j in combinations(range(n),2):
        if (i<a)!=(j<a) or col[i]==col[j]: continue
        vals=[]
        for k in (range(a,n) if i<a else range(a)):
            z=zvar[tuple(sorted((i,j,k)))]
            vals.append(z); ctr[k].append(z)
        add(*vals)
        for u,v in combinations(vals,2): add(-u,-v)
    for g in ctr: add(*g)
    for h in range(n):
        J=[i for i in range(n) if col[i]!=col[h]]
        for tt in combinations(J,3):
            for i,j,k in permutations(tt):
                # If slope_i <= slope_j <= slope_k then not slope_k < slope_i.
                add(lt[h,j,i],lt[h,k,j],-lt[h,k,i])
    with Solver(name='cadical195',bootstrap_with=clauses) as so:
        so.conf_budget(budget)
        res=so.solve_limited()
        if res is True:
            M=set(so.get_model())
            cols=sorted(range(d),key=lambda j:sum(before[i,j] in M for i in range(d) if i!=j))
            return "survives",(cols, sorted(t for t,z in zvar.items() if z in M))
        return ("excluded" if res is False else "budget"),None

start=monotonic()
for a,b,cap,budget in [(4,4,8,3000),(4,5,8,3000),(5,5,20,5000),
                         (5,6,25,4000),(6,6,48,4000),(6,7,48,4000),
                         (7,7,48,4000),(7,9,38,4000),(8,8,38,4000)]:
    t=monotonic(); stats=Counter()
    shapes=sorted(profiles(a,b),key=lambda z:(sum(map(len,z)),z))
    for A,B in shapes:
        if monotonic()-t>cap or monotonic()-start>282: break
        res,obj=test(A,B,budget)
        stats[res]+=1
        if res=='survives' and stats[res]<=2:
            print("SURVIVING COVER",A,B,obj,flush=True)
    print("SIZES",a,b,"profiles",len(shapes),"tested",dict(stats),
          "seconds",round(monotonic()-t,2),flush=True)
    if monotonic()-start>282: break
```
