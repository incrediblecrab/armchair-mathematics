```python
from itertools import combinations
from time import monotonic
from collections import defaultdict
import numpy as np
from pysat.formula import IDPool
from pysat.card import CardEnc
from pysat.solvers import Cadical195

start=monotonic()
V=range(14); N=16383; X=127; Y=N^X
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
O=[4]*7+[5]*7; I=[5]*7+[4]*7
known={(9,3),(10,2)}
SL=[]; SR=[]
for s in D:
    if s.bit_count()!=3: continue
    live=N^s
    l=(live-1)&live
    while l:
        r=live^l
        if min(l.bit_count(),r.bit_count())>=2:
            SL.append(l); SR.append(r)
        l=(l-1)&live
SL=np.array(SL,np.uint16); SR=np.array(SR,np.uint16)
A=np.arange(N+1,dtype=np.uint16)
pc=np.array([i.bit_count() for i in range(N+1)],dtype=np.uint8)

def run(shape,ell,full,initial,seconds):
    deadline=min(start+276,monotonic()+seconds)
    l,r,t,z=shape
    lo=[0]*14; hi=[N^(1<<i) for i in V]
    for b,c,(u,v) in ((l,r,(9,3)),(t,z,(10,2))):
        for i in bits(b): hi[i]&=~c
        hi[u]|=1<<v; lo[u]|=1<<v
    low,high=(4,6) if ell is None else (ell,ell)
    while True:
        old=(tuple(lo),tuple(hi))
        for deg in (O,I):
            for i,k in enumerate(deg):
                if not(lo[i].bit_count()<=k<=hi[i].bit_count()) or lo[i]&~hi[i]:
                    print("degree contradiction",shape,ell); return False
                if lo[i].bit_count()==k: hi[i]=lo[i]
                if hi[i].bit_count()==k: lo[i]=hi[i]
            lo=tr(lo); hi=tr(hi)
        for ii,m,d in ((range(7),Y,0),(range(7,14),X,7)):
            b=sum((lo[i]&m).bit_count() for i in ii)
            c=sum((hi[i]&m).bit_count() for i in ii)
            if b>high+d or c<low+d: print("block contradiction",shape,ell); return False
            if b==high+d:
                for i in ii: hi[i]&=~m|lo[i]
            if c==low+d:
                for i in ii: lo[i]|=hi[i]&m
        if old==(tuple(lo),tuple(hi)): break

    p=IDPool(); a={(i,j):p.id() for i in V for j in bits(hi[i])}
    zero=p.id(); cnf=[[-zero]]
    cnf += [[a[i,j]] for i in V for j in bits(lo[i])]
    def card(ls,k,op):
        if op=='atmost' and k>=len(ls) or op=='atleast' and k<=0: return []
        if k<0 or k>len(ls): return [[]]
        if not ls: return []
        return getattr(CardEnc,op)(lits=ls,bound=k,vpool=p).clauses
    for i in V:
        cnf+=card([a[i,j] for j in bits(hi[i]&~lo[i])],O[i]-lo[i].bit_count(),'equals')
        col=tr(lo)[i]; top=tr(hi)[i]
        cnf+=card([a[j,i] for j in bits(top&~col)],I[i]-col.bit_count(),'equals')
    H=[e for e in a if e[0]>=7>e[1]]
    F=[e for e in a if e[0]<7<=e[1]]
    for es,d in ((F,0),(H,7)):
        forced=sum(lo[i]>>j&1 for i,j in es)
        free=[a[i,j] for i,j in es if not lo[i]>>j&1]
        if low==high: cnf+=card(free,low+d-forced,'equals')
        else: cnf+=card(free,low+d-forced,'atleast')+card(free,high+d-forced,'atmost')
        for s in D:
            if s.bit_count()==3:
                cnf.append([a[u,v] for u,v in es if not (s>>u|s>>v)&1])
    for u,w in combinations(range(7,14),2):
        for v,j in combinations(bits(hi[u]&hi[w]&X),2):
            cnf.append([-a[u,v],-a[u,j],-a[w,v],-a[w,j]])
    for u,v,w in combinations(range(7,14),3):
        for i in bits(hi[u]&hi[v]&X):
            for j in bits(hi[v]&hi[w]&X&~(1<<i)):
                for k in bits(hi[w]&hi[u]&X&~((1<<i)|(1<<j))):
                    cnf.append([-a[u,i],-a[v,i],-a[v,j],-a[w,j],-a[w,k],-a[u,k]])

    # Lex-order only genuinely interchangeable labels, by incidences with fixed labels.
    groups=defaultdict(list)
    special={2,3,5,9,10,12}
    for i in set(V)-special:
        groups[(i//7,tuple(m>>i&1 for m in shape))].append(i)
    anchors=sorted(special|{g[0] for g in groups.values() if len(g)==1})
    def key(i):
        return [a.get(e,zero) for j in anchors for e in ((i,j),(j,i))]
    for members in groups.values():
        members.sort()
        for u,v in zip(members,members[1:]):
            pref=None
            for b,c in zip(key(u),key(v)):
                if b==c: continue
                pre=[] if pref is None else [-pref]
                cnf.append(pre+[b,-c])
                nxt=p.id()
                cnf.extend([pre+[b,c,nxt],pre+[-b,-c,nxt]])
                pref=nxt

    def flags(low,high,deg,heavy):
        bad=np.zeros(len(A),dtype=np.uint16); req=bad.copy()
        for i,(l,h,k) in enumerate(zip(low,high,deg)):
            crossed=pc[A&l]; cap=pc[(A^N)&h]
            need=(crossed!=0)|(cap<k)
            impossible=(crossed>=2)|(cap+1<k) if heavy>>i&1 else need
            bad|=impossible.astype(np.uint16)<<i
            req|=need.astype(np.uint16)<<i
        return bad,req
    bl,ql=flags(lo,hi,O,Y); br,qr=flags(tr(lo),tr(hi),I,X)
    q=SL&ql[SR]; b=SR&qr[SL]
    ix=np.flatnonzero((q==0)&(b==0))
    if len(ix)>15000: ix=ix[::(len(ix)+14999)//15000]
    cnf+=list({tuple(a[i,j] for i in bits(lm) for j in bits(hi[i]&rm))
               for lm,rm in zip(SL[ix].tolist(),SR[ix].tolist())})
    good=((SL&bl[SR])==0)&((SR&br[SL])==0)&(pc[q]<=1)&(pc[b]<=1)
    ls,rs,q,b=SL[good],SR[good],q[good],b[good]
    tails=np.where(q,q,ls&Y); heads=np.where(b,b,rs&X)
    gates={}
    for e in H:
        if e in known: continue
        u,v=e
        ok=((tails>>u)&(heads>>v)&1)!=0
        if not ok.any():
            if full: cnf.append([-a[e]])
            continue
        sel=a[e] if full else p.id()
        gates[e]=sel
        if not full: cnf.append([-sel,a[e]])
        side=[ls[ok],rs[ok]]; side.append(N^(side[0]|side[1]))
        av=[[p.id() for i in V] for side_no in range(3)]
        for i in V:
            dom=[vec[i] for vec in av]
            cnf.append([-sel]+dom)
            for x,y in combinations(dom,2): cnf.append([-x,-y])
        cnf+=card(av[2],3,'atmost')
        # Project the list of degree-compatible partitions to unary and binary
        # domains. Every genuine private partition survives these implications.
        always=[int(np.bitwise_and.reduce(m)) for m in side]
        ever=[int(np.bitwise_or.reduce(m)) for m in side]
        for j in range(3):
            for i in bits(always[j]): cnf.append([-sel,av[j][i]])
            for i in bits(N^ever[j]): cnf.append([-av[j][i]])
            for i in bits(ever[j]&~always[j]):
                sub=(side[j]>>i&1)!=0
                for m,vs in zip(side,av):
                    appears=int(np.bitwise_or.reduce(m[sub]))
                    for k in bits(N^appears):
                        if k>i: cnf.append([-av[j][i],-vs[k]])
        for i,j in a:
            if (i,j)!=e:
                cnf.append([-av[0][i],-av[1][j]]+([] if lo[i]>>j&1 else [-a[i,j]]))
    solver=Cadical195(bootstrap_with=cnf)
    print("instance",shape,"ell",ell,"full",full,"clauses",len(cnf),"variable heavy witnesses",len(gates),flush=True)
    import networkx as nx
    def test(asm,budget):
        while monotonic()<deadline:
            solver.conf_budget(budget)
            ans=solver.solve_limited(assumptions=asm)
            if ans is not True: return ans,None
            yes=set(z for z in solver.get_model() if z>0)
            rows=[mask(j for j in bits(hi[i]) if a[i,j] in yes) for i in V]
            cols=tr(rows); assert [r.bit_count() for r in rows]==O and [r.bit_count() for r in cols]==I
            bad=set()
            for s in D:
                live=N^s; root=(live&-live).bit_length()-1
                for adj,rev in ((rows,False),(cols,True)):
                    m=reach(adj,root,live)
                    if m!=live:
                        x,y=(live^m,m) if rev else (m,live^m)
                        bad.add(tuple(a[i,j] for i in bits(x) for j in bits(hi[i]&y)))
            G=nx.Graph()
            G.add_edges_from((i,j) for i,j in H if rows[i]>>j&1)
            for cyc in nx.cycle_basis(G):
                bad.add(tuple(-a[max(i,j),min(i,j)] for i,j in zip(cyc,cyc[1:]+cyc[:1])))
            if not bad: return True,rows
            for cl in bad: solver.add_clause(cl)
        return None,None
    def certify(rows):
        wit={}
        for u in V:
            for v in bits(rows[u]):
                rows[u]^=1<<v
                for s in D:
                    if not(s>>u|s>>v)&1 and not reach(rows,u,N^s)>>v&1:
                        wit[u,v]=tuple(bits(s)); break
                rows[u]^=1<<v
        h={e:w for e,w in wit.items() if e in H}
        assert known<=set(h)
        ell0=sum((r>>7).bit_count() for r in rows[:7])
        assert len(wit)==63-(ell0+7)+len(h)
        print("470 passed ell",ell0,"critical",len(wit),"rows",rows,"heavy",h,flush=True)
        if len(wit)==63: print("COUNTEREXAMPLE CERTIFICATE",wit,flush=True); raise SystemExit
        return len(h)
    if full:
        ans=None
        while ans is None and monotonic()<deadline:
            ans,rows=test([],48000)
        if ans: certify(rows)
        print("all-private result",shape,ell,ans,"elapsed total",round(monotonic()-start,1),flush=True)
        solver.delete(); return ans
    best,upper=initial
    # Branch on actual heavy arcs required critical; reject all supersets of
    # a failed core. No separate per-arc witnesses are counted as simultaneous.
    pool=list(gates.values())
    dead=set()
    for size in range(1,upper-1):
        if best==upper or monotonic()>=deadline: break
        pending=[sel for sel in combinations(pool,size) if not any(c<=set(sel) for c in dead)]
        if not pending: upper=min(upper,size+1); break
        print("extra critical arcs",size,"subsets after pruning",len(pending),flush=True)
        hit=False
        for budget in (2500,12000,55000):
            todo=[]
            for idx,sel in enumerate(pending):
                if monotonic()>=deadline:
                    todo+=pending[idx:]; break
                ans,rows=test(list(sel),budget)
                if ans is False:
                    core=frozenset(solver.get_core() or [])
                    dead.add(core); solver.add_clause([-x for x in core])
                elif ans is True:
                    hit=True
                    if size+2>best: best=max(best,certify(rows))
                else: todo.append(sel)
            pending=todo
            if not pending or monotonic()>=deadline: break
        if not hit and not pending: upper=min(upper,size+1); break
    print("optimized interval",shape,ell,best,upper,"elapsed total",round(monotonic()-start,1),flush=True)
    solver.delete()

last=(1619,10632,1107,10636)
ans=run(last,None,True,None,85)
if ans is None:
    for ell in (4,5,6): run(last,ell,True,None,32)
run((12163,88,11264,479),6,False,(4,6),130)
```
