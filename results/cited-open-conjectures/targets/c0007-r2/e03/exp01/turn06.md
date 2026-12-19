```python
from itertools import combinations as C
from math import comb
from time import monotonic
from pysat.solvers import Solver
from pysat.card import CardEnc, EncType, ITotalizer

start = monotonic()
seed25 = 0xac6ddbb66dfbbdb7b696ffefbedf15bfaf9a25f3ffefbbfdf77af9ff7ffba07f3d0cffddc0
seed18 = 0x10b6fbcd7d6eb15febc2bf3cc0bcff79fdf9c0

def instance(n,k,d,redlo,redhi):
    V=range(n)
    pairs=list(C(V,2))
    E={e:i+1 for i,e in enumerate(pairs)}  # positive = blue
    F=[]
    nv=len(E)
    T=10**8
    def add(*cl):
        if T not in cl:
            F.append([x for x in cl if x!=-T])
    cache={}
    def AND(x,y):
        nonlocal nv
        if x==-T or y==-T or x==-y: return -T
        if x==T or x==y: return y
        if y==T: return x
        key=tuple(sorted((x,y)))
        if key not in cache:
            nv+=1
            cache[key]=nv
            add(-x,-y,nv); add(x,-nv); add(y,-nv)
        return cache[key]
    def OR(x,y):
        return -AND(-x,-y)
    def bound(xs,b,lower=False):
        nonlocal nv
        b-=xs.count(T)
        ys=[x for x in xs if abs(x)!=T]
        if lower:
            ys,b=[-x for x in ys],len(ys)-b
        if b<0: F.append([])
        elif b==0: F.extend([[-x] for x in ys])
        elif b<len(ys):
            cc=CardEnc.atmost(lits=ys,bound=b,top_id=nv,encoding=EncType.seqcounter)
            nv=cc.nv
            F.extend(cc.clauses)
    # Exact reachability: to extend, the new edge must be blue, but
    # need not itself have been reachable at the preceding length.
    # Separately peel leftmost/rightmost surviving edges for edge accounting.
    reach=E.copy()
    peel=E.copy()
    missing=[]
    for r in range(4):
        nr={}; np={}
        lo=(r+1)//2
        hi=n-r//2
        for anchor in V:
            seq=range(anchor) if r%2==0 else range(n-1,anchor,-1)
            anyreach=anypeel=-T
            for other in seq:
                e=tuple(sorted((anchor,other)))
                nr[e]=AND(E[e],anyreach)
                np[e]=AND(peel[e],anypeel)
                anyreach=OR(anyreach,reach[e])
                anypeel=OR(anypeel,peel[e])
            if (lo<anchor<hi if r%2==0 else lo<=anchor<hi-1):
                missing.append(-anypeel)
            else:
                add(-anypeel)
        reach,peel=nr,np
    for v in reach.values(): add(-v)
    for v in peel.values(): add(-v)
    assert len(missing)==4*n-10
    # Each nonmissing slot removes one distinct blue edge.
    cap=4*n-10
    bound(missing,cap-(len(E)-redhi))
    bound(missing,cap-(len(E)-redlo),lower=True)
    bmin=n-1-d
    total_excess=2*cap-n*bmin
    extras=[]
    for i in V:
        incident=[E[tuple(sorted((i,j)))] for j in V if i!=j]
        bound(incident,bmin,lower=True)
        if total_excess<=7:
            with ITotalizer(lits=incident,ubound=min(len(incident)-1,bmin+total_excess),
                            top_id=nv) as tot:
                F.extend(tot.cnf.clauses); nv=tot.top_id
                extras+=tot.rhs[bmin:bmin+total_excess]
                if len(tot.rhs)>bmin+total_excess: add(-tot.rhs[bmin+total_excess])
    if extras:
        # Tie 2*missing + total degree excess to its small exact budget.
        # Distinct aliases avoid repeated literals in the cardinality input.
        copies=[]
        for x in missing:
            if abs(x)==T:
                copies.append(x)
            else:
                nv+=1; add(-nv,x); add(nv,-x); copies.append(nv)
        bound(extras+missing+copies,total_excess)
    if k:
        for q in C(V,k):
            add(*(E[e] for e in C(q,2)))
    return F,nv,pairs

def verify(n,k,d,pairs,pos):
    red={e for i,e in enumerate(pairs,1) if i not in pos}
    ks=sum(all(e in red for e in C(q,2)) for q in C(range(n),k)) if k else None
    aps=sum(not any(e in red for e in ((a,f),(b,f),(b,e),(c,e),(c,h)))
            for a,b,c,h,e,f in C(range(n),6))
    deg=[sum(i in e for e in red) for i in range(n)]
    assert aps==0 and (not k or ks==0) and max(deg)<=d
    return hex(sum(1<<i for i,e in enumerate(pairs) if e in red)),len(red),ks,aps,deg

def checkproof(F,proof):
    count=0
    with Solver(name='m22',bootstrap_with=F) as s:
        for row in proof:
            w=row.split()
            if not w or w[0]=='d': continue
            assert w[-1]=='0'
            cl=list(map(int,w[:-1]))
            assert not s.propagate(assumptions=[-x for x in cl])[0],(count,cl)
            s.add_clause(cl)
            count+=1
        assert not s.propagate()[0]
    return count

def run(n,k,d,lo,hi,budget):
    F,nv,es=instance(n,k,d,lo,hi)
    seed=seed25 if n==25 else seed18
    print("instance",n,k,d,lo,hi,"variables",nv,"clauses",len(F),flush=True)
    with Solver(name='g4',bootstrap_with=F,with_proof=True) as s:
        s.set_phases([-(i+1) if seed>>i&1 else i+1 for i in range(len(es))])
        s.conf_budget(budget)
        ans=s.solve_limited()
        print("result",ans,"conflicts",s.accum_stats()['conflicts'],
              "elapsed",round(monotonic()-start,1),flush=True)
        if ans is True:
            out=verify(n,k,d,es,set(s.get_model()))
            assert lo<=out[1]<=hi
            print("checked",out,flush=True)
        elif ans is False:
            proof=s.get_proof()
    if ans is False:
        print("checked RUP additions",checkproof(F,proof),flush=True)
    return ans

# Sanity check the directional and edge-accounting encodings against a
# known ordered avoider, then test the nearly regular degree-17 branch.
F,nv,es=instance(18,4,12,94,94)
with Solver(name='m22',bootstrap_with=F) as s:
    assert s.solve(assumptions=[-(i+1) if seed18>>i&1 else i+1 for i in range(len(es))])
print("known 18-colouring passes both recurrences and exact slot count",flush=True)
shape=run(25,0,17,210,212,22000)
if shape is not False:
    ans=run(25,5,17,210,212,110000)
    if ans is None and monotonic()-start<180:
        run(25,5,17,212,212,75000)
if monotonic()-start<185:
    run(18,4,11,92,96,65000)
```
