```python
from itertools import combinations, permutations, product
from collections import Counter, defaultdict
from time import monotonic
import numpy as np
import networkx as nx
from pysat.formula import IDPool
from pysat.card import CardEnc
from pysat.solvers import Cadical195

start=monotonic()
V=range(14); N=16383; X=127; Y=N^X
E=[(i,j) for i in V for j in V if i!=j]
H=[e for e in E if e[0]>=7>e[1]]
F=[e for e in E if e[0]<7<=e[1]]
K={(9,3),(10,2)}
O=[4]*7+[5]*7; I=[5]*7+[4]*7
def bits(b):
    while b:
        x=b&-b; yield x.bit_length()-1; b-=x
def mask(it): return sum(1<<int(i) for i in it)
def tr(rows): return [mask(i for i in V if rows[i]>>j&1) for j in V]
D=[mask(c) for k in range(4) for c in combinations(V,k)]
assert len(D)==470
def reach(rows,u,live):
    seen=todo=1<<u
    while todo:
        b=todo&-todo
        new=rows[b.bit_length()-1]&live&~seen
        todo=(todo^b)|new; seen|=new
    return seen
def card(ls,k,op,p):
    if op=='atmost' and k>=len(ls) or op=='atleast' and k<=0: return []
    if not 0<=k<=len(ls): return [[]]
    if not ls: return []
    return getattr(CardEnc,op)(lits=ls,bound=k,vpool=p).clauses

P=IDPool(); a={e:P.id() for e in E}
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
selectors={}
for ell in (4,5,6):
    selectors[ell]=p=P.id()
    for c in card([a[e] for e in F],ell,'equals',P):
        cnf.append([-p]+c)
base=Cadical195(bootstrap_with=cnf); shared=set()

def solve(sol,ass,budget,deadline,transfer=False):
    while monotonic()<deadline:
        sol.conf_budget(budget)
        ans=sol.solve_limited(assumptions=ass)
        if ans is not True: return ans,None
        yes={b for b in sol.get_model() if b>0}
        rows=[mask(j for j in V if j!=i and a[i,j] in yes) for i in V]
        cols=tr(rows)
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
            if c not in shared:
                shared.add(c)
                if transfer: base.add_clause(c)
    return None,None

best={4:2,5:3,6:4}
def inspect(rows,sh):
    w={}
    for u,v in H:
        if not rows[u]>>v&1: continue
        rows[u]^=1<<v
        for s in D:
            if not (s>>u|s>>v)&1 and not reach(rows,u,N^s)>>v&1:
                w[u,v]=tuple(bits(s)); break
        rows[u]^=1<<v
    ell=sum((r>>7).bit_count() for r in rows[:7])
    l,r,t,z=sh
    assert all([(i,j) for i in bits(b) for j in bits(rows[i]&c)]==[e]
               for b,c,e in ((l,r,(9,3)),(t,z,(10,2))))
    assert K<=set(w)
    if len(w)>best[ell]:
        best[ell]=len(w)
        print("NEW lower by ell",ell,len(w),"shores",sh,"rows",rows,"witnesses",w,flush=True)
    if len(w)==7+ell:
        for u in V:
            for v in bits(rows[u]):
                rows[u]^=1<<v
                w[u,v]=next(tuple(bits(s)) for s in D if not(s>>u|s>>v)&1 and not reach(rows,u,N^s)>>v&1)
                rows[u]^=1<<v
        print("COUNTEREXAMPLE after 470 deletions",rows,w,flush=True)
        raise SystemExit
    return len(w)

# L1,L2 identify the canonical shapes; both R shores follow from their specified separators.
pairs=[(1619,1107),(576,11648),(643,11608),(720,11520),(899,11352),
       (1618,1106),(1618,1107),(1618,9298),(1618,9299),(1619,1106),
       (1619,9298),(9792,9280),(9810,1106),(9810,9298),(9811,1106),
       (11776,11264),(11856,11264),(12032,11264),(12032,11520),
       (12112,11264),(12160,11264),(12160,11520),(12160,11648),
       (12224,1088),(12224,9280),(12224,11264),(12224,11520),
       (12240,1088),(12240,1104),(12240,9280),(12240,9296),(12240,11264)]
def shape(l,t): return l,N^(l|mask([2,5,12])),t,N^(t|mask([5,9,12]))
def assumptions(sh):
    l,r,t,z=sh
    return [-a[i,j] for i,j in E if (i,j) not in K and (l>>i&r>>j&1 or t>>i&z>>j&1)]
res={}; seeds=defaultdict(list)
for budget in (1500,10000,50000):
    for pair in pairs:
        sh=shape(*pair)
        for ell in (4,5,6):
            key=(pair,ell)
            if res.get(key) is not None: continue
            ans,rows=solve(base,assumptions(sh)+[selectors[ell]],budget,start+42)
            res[key]=ans
            if ans:
                seeds[pair].append(rows)
                inspect(rows,sh)
    if None not in res.values() or monotonic()>start+41: break
for ell in (4,5,6):
    print("ell",ell,"32 shape census",dict(Counter(str(res[pair,ell]) for pair in pairs)),flush=True)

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
        crossed=pc[A&l]; cap=pc[(A^N)&h]; need=(crossed!=0)|(cap<k)
        bad|=(((crossed>=2)|(cap+1<k)) if heavy>>i&1 else need).astype(np.uint16)<<i
        req|=need.astype(np.uint16)<<i
    return bad,req

def go(pair,old_upper,deadline):
    sh=shape(*pair); ass=assumptions(sh)
    if not seeds[pair]:
        print("no seed",pair,flush=True); return old_upper
    # Intersect model assignments to find which arc polarities still need probing.
    fixed={abs(x) for x in ass}|{a[e] for e in K}
    maybe={a[e] if seeds[pair][0][e[0]]>>e[1]&1 else -a[e] for e in E if a[e] not in fixed}
    def lits(rows): return {a[i,j] if rows[i]>>j&1 else -a[i,j] for i,j in E}
    for rows in seeds[pair][1:]: maybe.intersection_update(lits(rows))
    forced=set(ass)|{a[e] for e in K}
    for v in sorted(maybe.copy(),key=abs):
        if v not in maybe or monotonic()>deadline-2: continue
        ans,rows=solve(base,ass+[-v],750,min(deadline,monotonic()+.2))
        if ans is False: forced.add(v)
        if ans is True: maybe.intersection_update(lits(rows))
    lo=[mask(j for j in V if i!=j and a[i,j] in forced) for i in V]
    hi=[mask(j for j in V if i!=j and -a[i,j] not in forced) for i in V]

    # All symmetry images are valid for this *shape*, even for probes whose
    # individual conflict budgets differed. Close proved unit clauses first.
    spec={2,3,5,9,10,12}; groups=defaultdict(list)
    for i in sorted(set(V)-spec): groups[i//7,tuple(m>>i&1 for m in sh)].append(i)
    groups=list(groups.values())
    perms=[]
    for imgs in product(*(permutations(g) for g in groups)):
        perm=list(V)
        for g,img in zip(groups,imgs):
            for i,j in zip(g,img): perm[i]=j
        perms.append(perm)
    orient={abs(x):x>0 for x in forced}
    for e in E:
        if a[e] not in orient: continue
        for f in perms:
            u,v=f[e[0]],f[e[1]]
            if orient[a[e]]: lo[u]|=1<<v; forced.add(a[u,v])
            else: hi[u]&=~(1<<v); forced.add(-a[u,v])
    assert not any(b&~c for b,c in zip(lo,hi))
    bl,ql=flags(lo,hi,O,Y); br,qr=flags(tr(lo),tr(hi),I,X)
    q=SL&ql[SR]; b=SR&qr[SL]
    good=((SL&bl[SR])==0)&((SR&br[SL])==0)&(pc[q]<=1)&(pc[b]<=1)
    ls,rs,q,b=SL[good],SR[good],q[good],b[good]
    tails=np.where(q,q,ls&Y); heads=np.where(b,b,rs&X)
    p=IDPool(start_from=P.top+1)
    f=cnf.copy()+[list(c) for c in shared]+[[v] for v in forced]
    gates={}
    for e in H:
        u,v=e
        if e in K or not hi[u]>>v&1: continue
        ix=((tails>>u)&(heads>>v)&1)!=0
        n=int(np.count_nonzero(ix))
        if not n: continue
        gates[e]=g=p.id(); f.append([-g,a[e]])
        side=[ls[ix],rs[ix]]
        if n<=220:
            # Direct disjunction of zero rectangles after removing e.
            options=set()
            for l,r in zip(side[0].tolist(),side[1].tolist()):
                options.add(tuple(a[i,j] for i in bits(l) for j in bits(hi[i]&r) if (i,j)!=e))
            ws=[]
            for opt in options:
                w=p.id(); ws.append(w)
                for j in opt: f.append([-w,-j])
            f.append([-g]+ws)
            continue
        side.append(N^(side[0]|side[1]))
        av=[[p.id() for _ in V] for _ in side]
        for i in V:
            dom=[vec[i] for vec in av]
            f.append([-g]+dom)
            for x in dom: f.append([-x,g])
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
    sol=Cadical195(bootstrap_with=f)
    # No matrix lex leader: all permutations below really act on the feasible set.
    gs=sorted(gates.values())
    sym=[{gates[e]:gates[perm[e[0]],perm[e[1]]] for e in gates} for perm in perms]
    sat=set(); dead=set(); lower=max(inspect(r,sh) for r in seeds[pair])
    def orbit(key):
        return {tuple(sorted(m[g] for g in key)) for m in sym}
    def impossible(key):
        return any(s in dead for k in range(1,len(key)+1) for s in combinations(key,k))
    def fresh(k):
        visited=set(); tmp=[]
        for key in combinations(gs,k):
            if key in visited or impossible(key): continue
            orb=orbit(key); visited.update(orb)
            if not any(t in sat for t in orb): tmp.append(key)
        return tmp
    def record(key,ans,rows):
        nonlocal lower
        if ans is False:
            core=tuple(sorted(sol.get_core() or []))
            assert core and set(core)<=set(key)
            for c in orbit(core):
                if c not in dead: sol.add_clause([-x for x in c]); dead.add(c)
        elif ans:
            sc=inspect(rows,sh); assert sc>=len(key)+2; lower=max(lower,sc)
            for k in range(1,len(key)+1):
                for sub in combinations(key,k): sat.update(orbit(sub))
    # Relaxation over simultaneously selectable gates, using proved forbidden
    # subsets only. Avoid mistaking unvisited subsets for infeasible ones.
    def upper():
        csol=Cadical195(bootstrap_with=[[-x for x in c] for c in dead])
        high=old_upper
        while high>lower:
            j=high-2
            act=p.id()
            for c in card(gs,j,'atleast',p): csol.add_clause([-act]+c)
            if csol.solve(assumptions=[act]): break
            high-=1
        csol.delete(); return high
    for k in (1,2,3,4):
        if monotonic()>=deadline-.2: break
        todo=fresh(k)
        for budget in (700,4000,16000):
            nxt=[]
            for idx,key in enumerate(todo):
                if monotonic()>=deadline-.15: nxt+=todo[idx:]; break
                if impossible(key) or key in sat: continue
                ans,rows=solve(sol,list(key),budget,deadline,True)
                if ans is None: nxt.append(key)
                else: record(key,ans,rows)
            todo=nxt
            if not todo or monotonic()>=deadline-.15: break
        if upper()<=max(4,lower): break
    high=upper(); sol.delete()
    print("orbit-screen",pair,"shape automorphisms",len(perms),"dead subsets",dict(Counter(map(len,dead))),
          "interval",(lower,high),"elapsed",round(monotonic()-start,1),flush=True)
    return high

hard=[((1618,1106),9),((1619,1106),9),((11776,11264),12),((12032,11520),11),
      ((12160,11520),5),((12160,11648),12),((12224,11264),7),((12224,11520),5),
      ((12240,11264),8),((1619,1107),12)]
upper={}
for i,(pair,u) in enumerate(hard):
    remaining=start+270-monotonic()
    if remaining<2:
        upper[pair]=u; continue
    upper[pair]=go(pair,u,monotonic()+min(39,remaining/(len(hard)-i)))
print("broad best witnessed by ell",best,"broad upper",max(4,*upper.values()),"residual upper bounds",upper)
```
