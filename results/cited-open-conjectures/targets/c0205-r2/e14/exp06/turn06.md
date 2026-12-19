```python
from itertools import combinations, combinations_with_replacement, product
from collections import Counter, defaultdict
from time import monotonic
import numpy as np
import networkx as nx
from pysat.formula import IDPool
from pysat.card import CardEnc
from pysat.solvers import Cadical195

start=monotonic()
V=range(14); X=127; Y=16256; N=X|Y
O=[4]*7+[5]*7; I=[5]*7+[4]*7
K={(9,3),(10,2)}
def bits(b):
    while b:
        x=b&-b; yield x.bit_length()-1; b-=x
def mask(it): return sum(1<<int(i) for i in it)
def tr(rows): return [mask(i for i in V if rows[i]>>j&1) for j in V]
def reach(rows,u,live):
    seen=todo=1<<u
    while todo:
        b=todo&-todo
        new=rows[b.bit_length()-1]&live&~seen
        todo=(todo^b)|new; seen|=new
    return seen
D=[mask(c) for k in range(4) for c in combinations(V,k)]
assert len(D)==470
E=[(i,j) for i in V for j in V if i!=j]
H=[e for e in E if e[0]>=7>e[1]]
F=[e for e in E if e[0]<7<=e[1]]
P=IDPool(); a={e:P.id() for e in E}
def card(ls,k,op,p):
    if op=='atmost' and k>=len(ls) or op=='atleast' and k<=0: return []
    if not 0<=k<=len(ls): return [[]]
    if not ls: return []
    return getattr(CardEnc,op)(lits=ls,bound=k,vpool=p).clauses
cnf=[]
for i in V:
    cnf+=card([a[i,j] for j in V if i!=j],O[i],'equals',P)
    cnf+=card([a[j,i] for j in V if i!=j],I[i],'equals',P)
cnf+=card([a[e] for e in F],6,'atmost',P)
for es in (H,F):
    for s in D:
        if s.bit_count()==3: cnf.append([a[u,v] for u,v in es if not(s>>u|s>>v)&1])
for u,w in combinations(range(7,14),2):
    for v,z in combinations(range(7),2):
        cnf.append([-a[u,v],-a[u,z],-a[w,v],-a[w,z]])
cnf += [[a[e]] for e in K]
base=Cadical195(bootstrap_with=cnf)
extra=set()
def graph(yes): return [mask(j for j in V if j!=i and a[i,j] in yes) for i in V]
def test(sol,ass,budget,deadline,globalize=False):
    while monotonic()<deadline:
        sol.conf_budget(budget)
        ans=sol.solve_limited(assumptions=ass)
        if ans is not True: return ans,None
        yes={b for b in sol.get_model() if b>0}
        rows=graph(yes); cols=tr(rows)
        assert [r.bit_count() for r in rows]==O and [r.bit_count() for r in cols]==I
        bad=set()
        for s in D:
            live=N^s; root=(live&-live).bit_length()-1
            for adj,rev in ((rows,False),(cols,True)):
                m=reach(adj,root,live)
                if m!=live:
                    l,r=(live^m,m) if rev else (m,live^m)
                    bad.add(tuple(a[i,j] for i in bits(l) for j in bits(r)))
        G=nx.Graph()
        G.add_edges_from((i,j) for i,j in H if rows[i]>>j&1)
        for cyc in nx.cycle_basis(G):
            bad.add(tuple(sorted(-a[max(i,j),min(i,j)] for i,j in zip(cyc,cyc[1:]+cyc[:1]))))
        if not bad: return True,rows
        for c in bad:
            sol.add_clause(c)
            if globalize: extra.add(c)
    return None,None
def choices(b):
    ids=[b+i for i in (0,1,4,6)]
    for sig in combinations_with_replacement(range(4),4):
        yield mask(i for i,s in zip(ids,sig) if s&1),mask(i for i,s in zip(ids,sig) if s&2)
def canon(l,t):
    return tuple(tuple(sorted((l>>i&1)+2*(t>>i&1) for i in [b,b+1,b+4,b+6]))
                 for b in (0,7))+((l>>10)&1,(t>>3)&1)
def swap(m): return ((m&127)<<7)|(m>>7)
def assumptions(sh):
    l,r,t,z=sh
    return [-a[i,j] for i,j in E if (i,j) not in K and (l>>i&r>>j&1 or t>>i&z>>j&1)]
shapes=[]
for (x,y),(z,w),i,j in product(choices(0),choices(7),range(2),range(2)):
    l=x|z|512|(i<<10); t=y|w|1024|(j<<3)
    r=N^(l|mask([2,5,12])); u=N^(t|mask([5,9,12]))
    if canon(l,t)<=canon(swap(u),swap(r)): shapes.append((l,r,t,u))
assert len(shapes)==2485
valid=[]; missing=[]
for sh in shapes:
    ass=assumptions(sh)
    ans,rows=test(base,ass,3500,start+28,True)
    if ans is None: missing.append(sh)
    if ans is True: valid.append((sh,rows))
for sh in missing.copy():
    ans,rows=test(base,assumptions(sh),50000,start+38,True)
    if ans is not None: missing.remove(sh)
    if ans is True: valid.append((sh,rows))
print("canonical shape baseline: feasible, undecided, infeasible",len(valid),len(missing),2485-len(valid)-len(missing),
      "undecided",missing,flush=True)

# Exact cut domains and row/column deficit propagation for private witnesses.
SL=[]; SR=[]
for s in D:
    if s.bit_count()!=3: continue
    live=N^s; l=(live-1)&live
    while l:
        r=live^l
        if min(l.bit_count(),r.bit_count())>=2: SL.append(l); SR.append(r)
        l=(l-1)&live
SL=np.array(SL,np.uint16); SR=np.array(SR,np.uint16)
A=np.arange(N+1,dtype=np.uint16)
pc=np.array([i.bit_count() for i in range(N+1)],dtype=np.uint8)
def flags(low,high,deg,heavy):
    bad=np.zeros(len(A),dtype=np.uint16); req=bad.copy()
    for i,(l,h,k) in enumerate(zip(low,high,deg)):
        crossed=pc[A&l]; cap=pc[(A^N)&h]
        need=(crossed!=0)|(cap<k)
        bad|=(((crossed>=2)|(cap+1<k)) if heavy>>i&1 else need).astype(np.uint16)<<i
        req|=need.astype(np.uint16)<<i
    return bad,req
def witnesses(rows):
    wit={}
    for u,v in H:
        if not rows[u]>>v&1: continue
        rows[u]^=1<<v
        for s in D:
            if not(s>>u|s>>v)&1 and not reach(rows,u,N^s)>>v&1:
                wit[u,v]=tuple(bits(s)); break
        rows[u]^=1<<v
    return wit
best=4
def inspect(sh,rows):
    global best
    wit=witnesses(rows); assert K<=set(wit)
    ell=sum((r>>7).bit_count() for r in rows[:7])
    if len(wit)>best:
        best=len(wit)
        print("NEW GLOBAL LOWER",best,"ell",ell,"shores",sh,"rows",rows,"witnesses",wit,flush=True)
    if len(wit)==ell+7:
        cert={}
        for u in V:
            for v in bits(rows[u]):
                rows[u]^=1<<v
                cert[u,v]=next(tuple(bits(s)) for s in D if not(s>>u|s>>v)&1 and not reach(rows,u,N^s)>>v&1)
                rows[u]^=1<<v
        print("COUNTEREXAMPLE after 470 deletions",rows,cert,flush=True)
        raise SystemExit
    return len(wit)
def optimize(sh,seed,deadline):
    ass=assumptions(sh); ass0=set(ass)
    # Probe admissible-arc support using the base solver. UNSAT is the only
    # outcome that fixes a variable; SAT completions can retire multiple probes.
    false0={v for v in a.values() if -v in ass0}
    true0={a[e] for e in K}
    maybe={a[e] if seed[e[0]]>>e[1]&1 else -a[e] for e in E if a[e] not in false0|true0}
    for lit in sorted(maybe.copy(),key=abs):
        if lit not in maybe or monotonic()>deadline-1.0: continue
        ans,rows=test(base,ass+[-lit],400,min(deadline,monotonic()+.10),True)
        if ans is False: (true0 if lit>0 else false0).add(abs(lit))
        if ans is True:
            maybe.intersection_update(a[i,j] if rows[i]>>j&1 else -a[i,j] for i,j in E)
    lo=[mask(j for j in V if i!=j and a[i,j] in true0) for i in V]
    hi=[mask(j for j in V if i!=j and a[i,j] not in false0) for i in V]
    f=cnf.copy()+[list(c) for c in extra]+[[-v] for v in false0]+[[v] for v in true0]
    p=IDPool(start_from=P.top+1)
    groups=defaultdict(list); spec={2,3,5,9,10,12}
    for i in set(V)-spec: groups[i//7,tuple(m>>i&1 for m in sh)].append(i)
    anchors=sorted(spec|{g[0] for g in groups.values() if len(g)==1})
    for grp in groups.values():
        grp.sort()
        for i,j in zip(grp,grp[1:]):
            pref=None
            for v in anchors:
                for b,c in ((a[i,v],a[j,v]),(a[v,i],a[v,j])):
                    pre=[] if pref is None else [-pref]
                    f.append(pre+[b,-c]); pref=p.id()
                    f+= [pre+[b,c,pref],pre+[-b,-c,pref]]
    bl,ql=flags(lo,hi,O,Y); br,qr=flags(tr(lo),tr(hi),I,X)
    q=SL&ql[SR]; b=SR&qr[SL]
    ix=np.flatnonzero((q==0)&(b==0))
    if len(ix)>4500: ix=ix[::(len(ix)+4499)//4500]
    f+=list({tuple(a[i,j] for i in bits(lm) for j in bits(hi[i]&rm))
             for lm,rm in zip(SL[ix].tolist(),SR[ix].tolist())})
    good=((SL&bl[SR])==0)&((SR&br[SL])==0)&(pc[q]<=1)&(pc[b]<=1)
    ls,rs,q,b=SL[good],SR[good],q[good],b[good]
    tails=np.where(q,q,ls&Y); heads=np.where(b,b,rs&X)
    gates={}
    for e in H:
        u,v=e
        if e in K or a[e] in false0: continue
        ix=((tails>>u)&(heads>>v)&1)!=0
        if not ix.any(): continue
        gates[e]=g=p.id(); f.append([-g,a[e]])
        side=[ls[ix],rs[ix]]; side.append(N^(side[0]|side[1]))
        av=[[p.id() for _ in V] for _ in side]
        for i in V:
            dom=[vec[i] for vec in av]
            f.append([-g]+dom)
            for x,y in combinations(dom,2): f.append([-x,-y])
        f+=card(av[2],3,'atmost',p)
        for vec,vs in zip(side,av):
            always=int(np.bitwise_and.reduce(vec)); ever=int(np.bitwise_or.reduce(vec))
            for i in bits(always): f.append([-g,vs[i]])
            for i in bits(N^ever): f.append([-vs[i]])
        for i in V:
            for j in bits(hi[i]):
                if (i,j)!=e:
                    f.append([-av[0][i],-av[1][j]]+([] if lo[i]>>j&1 else [-a[i,j]]))
        for w in bits(hi[u]&tr(hi)[v]):
            f.append([-g,-a[u,w],-a[w,v],av[2][w]])
        for w in bits(hi[u]&~(1<<v)):
            for j in bits(hi[w]&tr(hi)[v]&~(1<<u)):
                f.append([-g,-a[u,w],-a[w,j],-a[j,v],av[2][w],av[2][j]])
    solver=Cadical195(bootstrap_with=f)
    enabled=list(gates.values())
    lower=inspect(sh,seed); upper=min(12,len(enabled)+2)
    for e,g in gates.items():
        if monotonic()>deadline-1.0: break
        ans,rows=test(solver,[g],1000,deadline)
        if ans is False: solver.add_clause([-g]); enabled.remove(g)
        if ans is True: lower=max(lower,inspect(sh,rows))
    upper=min(upper,2+len(enabled))
    targets={}
    for budget in (2500,9500,35000):
        tried=set()
        while monotonic()<deadline:
            choices=[i for i in range(max(best,lower)+1,upper+1) if i not in tried]
            if not choices: break
            k=choices[(len(choices)-1)//2]
            if k not in targets:
                targets[k]=v=p.id()
                for c in card(enabled,k-2,'atleast',p): solver.add_clause([-v]+c)
            ans,rows=test(solver,[targets[k]],budget,deadline)
            if ans is False: upper=k-1
            elif ans is True:
                score=inspect(sh,rows); assert score>=k; lower=max(lower,score)
            else: tried.add(k)
    solver.delete()
    assert lower<=upper
    return lower,upper

# Begin with the shape whose all-private test was the most difficult.
last=(1619,10632,1107,10636)
valid.sort(key=lambda t:(t[0]!=last,t[0]))
res=[]
for idx,(sh,rows) in enumerate(valid):
    now=monotonic()
    if now>start+268: break
    sec=min(22.0 if sh==last else 10.0,(start+270-now)/(len(valid)-idx)*(2.5 if sh==last else 1.0))
    lo,hi=optimize(sh,rows,now+max(.3,sec)); res.append((sh,lo,hi))
    print("shape",sh,"interval",lo,hi,"global lower",best,"elapsed",round(monotonic()-start,1),flush=True)
print("global lower",best,"intervals by upper",dict(Counter(hi for _,_,hi in res)),
      "unprocessed",len(valid)-len(res),"unknown strength",missing,
      "above record",[(sh,h) for sh,l,h in res if h>best],flush=True)
```
