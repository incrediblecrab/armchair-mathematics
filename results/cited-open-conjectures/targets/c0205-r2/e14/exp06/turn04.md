```python
from itertools import combinations
from collections import Counter
from time import monotonic
import numpy as np
from pysat.card import CardEnc
from pysat.formula import IDPool
from pysat.solvers import Cadical195

start=monotonic()
V=range(14); X=127; Y=16256; N=X|Y
def bits(b):
    while b:
        x=b&-b; yield x.bit_length()-1; b-=x
def mask(it): return sum(1<<int(i) for i in it)
def tr(rows): return [mask(i for i in V if rows[i]>>j&1) for j in V]
def reach(rows,root,live):
    seen=todo=1<<root
    while todo:
        b=todo&-todo
        new=rows[b.bit_length()-1]&live&~seen
        todo=(todo^b)|new; seen|=new
    return seen
D=[mask(c) for k in range(4) for c in combinations(V,k)]
assert len(D)==470
out=[4]*7+[5]*7; ind=[5]*7+[4]*7
known={(9,3),(10,2)}
SL=[]; SR=[]
for s in D:
    if s.bit_count()!=3: continue
    live=N^s
    l=(live-1)&live
    while l:
        r=live^l
        if l.bit_count()>=2 and r.bit_count()>=2:
            SL.append(l); SR.append(r)
        l=(l-1)&live
SL=np.array(SL,dtype=np.uint16); SR=np.array(SR,dtype=np.uint16)
A=np.arange(N+1,dtype=np.uint16)
pc=np.array([i.bit_count() for i in range(N+1)],dtype=np.uint8)

def go(shape,ell,seconds,optimize):
    begin=monotonic(); deadline=min(start+274,begin+seconds)
    l,r,t,z=shape
    assert (l|r)==(N^mask([2,5,12])) and not l&r
    assert (t|z)==(N^mask([5,9,12])) and not t&z
    lo=[0]*14; hi=[N^(1<<i) for i in V]
    for b,c,(u,v) in ((l,r,(9,3)),(t,z,(10,2))):
        for i in bits(b): hi[i]&=~c
        hi[u]|=1<<v; lo[u]|=1<<v
    limits=(ell,ell) if ell is not None else (4,6)
    while True:
        old=(tuple(lo),tuple(hi))
        for deg in (out,ind):
            for i,k in enumerate(deg):
                assert lo[i].bit_count()<=k<=hi[i].bit_count() and not lo[i]&~hi[i]
                if lo[i].bit_count()==k: hi[i]=lo[i]
                if hi[i].bit_count()==k: lo[i]=hi[i]
            lo=tr(lo); hi=tr(hi)
        for ii,m,delta in ((range(7),Y,0),(range(7,14),X,7)):
            low,high=limits[0]+delta,limits[1]+delta
            lb=sum((lo[i]&m).bit_count() for i in ii)
            ub=sum((hi[i]&m).bit_count() for i in ii)
            assert lb<=high and ub>=low
            if lb==high:
                for i in ii: hi[i]&=~m|lo[i]
            if ub==low:
                for i in ii: lo[i]|=hi[i]&m
        if old==(tuple(lo),tuple(hi)): break

    p=IDPool()
    a={(i,j):p.id() for i in V for j in bits(hi[i])}
    h=[e for e in a if e[0]>=7 and e[1]<7]
    cnf=[[a[i,j]] for i in V for j in bits(lo[i])]
    def card(ls,k,op):
        if op=='atmost' and k>=len(ls) or op=='atleast' and k<=0: return []
        if not ls: return [] if k==0 else [[]]
        if k<0 or k>len(ls): return [[]]
        return getattr(CardEnc,op)(lits=ls,bound=k,vpool=p).clauses
    for i in V:
        cnf+=card([a[i,j] for j in bits(hi[i]&~lo[i])],out[i]-lo[i].bit_count(),'equals')
        col=tr(lo)[i]; top=tr(hi)[i]
        cnf+=card([a[j,i] for j in bits(top&~col)],ind[i]-col.bit_count(),'equals')
    for heavy in (False,True):
        es=h if heavy else [e for e in a if e[0]<7<=e[1]]
        forced=sum(lo[i]>>j&1 for i,j in es)
        free=[a[i,j] for i,j in es if not lo[i]>>j&1]
        k0,k1=[k+7*heavy-forced for k in limits]
        if k0==k1: cnf+=card(free,k0,'equals')
        else: cnf+=card(free,k0,'atleast')+card(free,k1,'atmost')
    for u,w in combinations(range(7,14),2):
        for v,j in combinations(bits(hi[u]&hi[w]&X),2):
            cnf.append([-a[u,v],-a[u,j],-a[w,v],-a[w,j]])

    # Necessary endpoint domains for a unique crossing of any oriented cut.
    def flags(low,high,deg,heavy):
        bad=np.zeros(len(A),dtype=np.uint16); req=bad.copy()
        for i,(l,h,k) in enumerate(zip(low,high,deg)):
            crossed=pc[A&l]; cap=pc[(A^N)&h]
            need=(crossed!=0)|(cap<k)
            impossible=(crossed>=2)|(cap+1<k) if heavy>>i&1 else need
            bad|=impossible.astype(np.uint16)<<i
            req|=need.astype(np.uint16)<<i
        return bad,req
    bl,ql=flags(lo,hi,out,Y); br,qr=flags(tr(lo),tr(hi),ind,X)
    q=SL&ql[SR]; b=SR&qr[SL]
    zero=(q==0)&(b==0)
    # Preload every locally feasible zero-crossing clause if the list is small;
    # if capped, missing strength clauses are always separated exactly below.
    ix=np.flatnonzero(zero)
    if len(ix)>10000: ix=ix[::(len(ix)+9999)//10000]
    cuts=set()
    for lm,rm in zip(SL[ix].tolist(),SR[ix].tolist()):
        cuts.add(tuple(a[i,j] for i in bits(lm) for j in bits(hi[i]&rm)))
    cnf+=list(cuts)
    good=((SL&bl[SR])==0)&((SR&br[SL])==0)&(pc[q]<=1)&(pc[b]<=1)
    ls,rs,q,b=SL[good],SR[good],q[good],b[good]
    tails=np.where(q,q,ls&Y); heads=np.where(b,b,rs&X)
    g={}
    for e in h:
        if e in known: continue
        u,v=e
        ok=((tails>>u)&(heads>>v)&1)!=0
        if not np.any(ok): continue
        left,right=ls[ok],rs[ok]
        g[e]=sel=p.id()
        cnf.append([-sel,a[e]])
        lv=[p.id() for _ in V]; rv=[p.id() for _ in V]; sv=[p.id() for _ in V]
        for i in V:
            cnf.extend([[lv[i],rv[i],sv[i]],[-lv[i],-rv[i]],[-sv[i],-rv[i]],[-sv[i],-lv[i]]])
        cnf+=card(sv,3,'atmost')
        for side,variables in ((left,lv),(right,rv),(N^(left|right),sv)):
            always=int(np.bitwise_and.reduce(side)); ever=int(np.bitwise_or.reduce(side))
            for i in bits(always): cnf.append([-sel,variables[i]])
            for i in bits(N^ever): cnf.append([-sel,-variables[i]])
        for i,j in a:
            if (i,j)!=e: cnf.append([-lv[i],-rv[j]]+([] if lo[i]>>j&1 else [-a[i,j]]))
    full=p.id()
    for e in h:
        if e not in known: cnf.append([-full,-a[e]]+([g[e]] if e in g else []))
    solver=Cadical195(bootstrap_with=cnf)
    def query(ass,budget):
        while monotonic()<deadline:
            solver.conf_budget(budget)
            ans=solver.solve_limited(assumptions=ass)
            if ans is not True: return ans,None
            yes=set(z for z in solver.get_model() if z>0)
            rows=[mask(j for j in bits(hi[i]) if a[i,j] in yes) for i in V]
            cols=tr(rows)
            assert [r.bit_count() for r in rows]==out and [c.bit_count() for c in cols]==ind
            assert all([(i,j) for i in bits(b) for j in bits(rows[i]&c)]==[e]
                       for b,c,e in ((l,r,(9,3)),(t,z,(10,2))))
            bad=set()
            for s in D:
                live=N^s; root=(live&-live).bit_length()-1
                for adj,rev in ((rows,False),(cols,True)):
                    m=reach(adj,root,live)
                    if m!=live:
                        x,y=(live^m,m) if rev else (m,live^m)
                        bad.add(tuple(a[i,j] for i in bits(x) for j in bits(hi[i]&y)))
            import networkx as nx
            G=nx.Graph()
            G.add_edges_from((i,j) for i,j in h if rows[i]>>j&1)
            for cycle in nx.cycle_basis(G):
                bad.add(tuple(-a[max(i,j),min(i,j)] for i,j in zip(cycle,cycle[1:]+cycle[:1])))
            if not bad: return True,rows
            for cl in bad: solver.add_clause(cl)
        return None,None
    best=-1
    def score(rows):
        nonlocal best
        found={}
        for u,v in h:
            if not rows[u]>>v&1: continue
            rows[u]^=1<<v
            for s in D:
                if not(s>>u|s>>v)&1 and not reach(rows,u,N^s)>>v&1:
                    found[u,v]=tuple(bits(s)); break
            rows[u]^=1<<v
        if len(found)>best:
            best=len(found)
            print("verified score",shape,ell,best,"rows",rows,"heavy witnesses",found,flush=True)
        return best
    print("instance",shape,ell,"preloaded cuts",len(cuts),"possible additional witness arcs",len(g),flush=True)
    fullstate=None
    for budget in (8000,40000,150000):
        fullstate,rows=query([full],budget)
        if fullstate is not None: break
    print("ALL-PRIVATE",shape,ell,fullstate,"elapsed",round(monotonic()-begin,2),flush=True)
    if fullstate:
        score(rows)
        cert={}
        for u in V:
            for v in bits(rows[u]):
                rows[u]^=1<<v
                cert[u,v]=next(tuple(bits(s)) for s in D if not(s>>u|s>>v)&1 and not reach(rows,u,N^s)>>v&1)
                rows[u]^=1<<v
        print("COUNTEREXAMPLE after 470 deletions",rows,cert,flush=True)
        raise SystemExit
    if not optimize:
        solver.delete(); return
    upper=7+limits[1]-(fullstate is False)
    possible=[]
    for e,ev in g.items():
        ans,rows=query([ev],4500)
        if ans is False: solver.add_clause([-ev])
        else:
            possible.append(ev)
            if ans: score(rows)
    upper=min(upper,2+len(possible))
    if best<2:
        ans,rows=query([],2000)
        if ans: score(rows)
    print("individual screen",ell,"additional not excluded",len(possible),"interval",best,upper,flush=True)
    targets={}
    for budget in (3000,12000,50000,180000):
        tried=set()
        while best<upper and monotonic()<deadline:
            unknown=[j for j in range(max(best+1,3),upper+1) if j not in tried]
            if not unknown: break
            k=unknown[(len(unknown)-1)//2]
            if k not in targets:
                targets[k]=v=p.id()
                for cl in card(possible,k-2,'atleast'): solver.add_clause([-v]+cl)
            ans,rows=query([targets[k]],budget)
            if ans is True:
                score(rows); assert best>=k
            elif ans is False: upper=k-1
            else: tried.add(k)
    print("FINAL INTERVAL",shape,ell,best,upper,"elapsed",round(monotonic()-begin,2),flush=True)
    solver.delete()

remaining=[(11776,475,11264,479),(12032,219,11520,223),
           (12160,91,11648,95),(1619,10632,1107,10636)]
for sh in remaining:
    go(sh,None,26,False)
fixed=(N^(88|mask([2,5,12])),88,11264,479)
for ell in (5,6):
    go(fixed,ell,78,True)
```
