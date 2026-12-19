```python
from itertools import combinations
from threading import Timer
from time import monotonic
from pysat.formula import IDPool
from pysat.card import CardEnc
from pysat.solvers import Glucose4
import networkx as nx

V = tuple(range(14))
X, Y = V[:7], V[7:]
E = [(u,v) for u in V for v in V if u != v]
H = [(u,v) for u in Y for v in X]
F = [(u,v) for u in X for v in Y]
ALL = (1 << 14) - 1
deletions = [sum(1 << i for i in c) for k in range(4) for c in combinations(V,k)]
assert len(deletions) == 470
known = {(9,3), (10,2)}
def reach(rows, start, live):
    seen = todo = 1 << start
    while todo:
        b = todo & -todo
        todo ^= b
        new = rows[b.bit_length()-1] & live & ~seen
        todo |= new
        seen |= new
    return seen

def experiment(ell, fixed, seconds):
    end = monotonic() + seconds
    d = {e: -1 for e in E}
    def force(e,b):
        assert d[e] in (-1,b)
        d[e] = b
    T, S = {3,4,6}, {2,5,12}
    U, Z = {10,11,13}, {9,12,5}
    for e in E:
        u,v = e
        if (u not in T|S and v in T) or (u in U and v not in U|Z):
            force(e, int(e in known))
        if fixed and e in F:
            force(e, int(v == 7+u and u < 4))
    margins = [([e for e in E if e[0]==u],4+(u>=7)) for u in V]
    margins += [([e for e in E if e[1]==v],4+(v<7)) for v in V]
    margins += [(F,ell),(H,7+ell)]
    while True:
        count = sum(x<0 for x in d.values())
        for edges,total in margins:
            free = [e for e in edges if d[e]<0]
            need = total - sum(d[e]==1 for e in edges)
            assert 0 <= need <= len(free)
            if need in (0,len(free)):
                for e in free: force(e,int(need!=0))
        if count == sum(x<0 for x in d.values()): break

    p = IDPool()
    a = {e:p.id() for e in E}
    cnf = []
    def card(lits,b,mode):
        if mode=='atleast' and b<=0 or mode=='atmost' and b>=len(lits): return []
        if not lits: return [] if b==0 else [[]]
        return getattr(CardEnc,mode)(lits=lits,bound=b,vpool=p).clauses
    for e,b in d.items():
        if b>=0: cnf.append([a[e] if b else -a[e]])
    for edges,total in margins:
        free = [a[e] for e in edges if d[e]<0]
        cnf.extend(card(free,total-sum(d[e]==1 for e in edges),'equals'))
    possible = [e for e in H if d[e]!=0]
    for u,w in combinations(Y,2):
        for v,z in combinations(X,2):
            c = [(u,v),(w,v),(u,z),(w,z)]
            if all(d[e]!=0 for e in c): cnf.append([-a[e] for e in c])
    g = {e:p.id() for e in possible}
    for e,enable in g.items():
        cnf.append([-enable,a[e]])
        if e in known:
            cnf.append([enable])
            continue
        L,R,Sv = [[p.id() for i in V] for j in range(3)]
        for i in V:
            cnf += [[L[i],R[i],Sv[i]],[-L[i],-R[i]],[-L[i],-Sv[i]],[-R[i],-Sv[i]]]
        cnf += card(Sv,3,'atmost')
        u,v=e
        cnf += [[-enable,L[u]],[-enable,R[v]]]
        for (i,j),val in d.items():
            if val!=0 and (i,j)!=e:
                c=[-L[i],-R[j]]
                cnf.append(c if val==1 else c+[-a[i,j]])
    solver = Glucose4(bootstrap_with=cnf)
    full=p.id()
    for e in possible: solver.add_clause([-full,-a[e],g[e]])
    cuts=set()
    best=-1
    upper=ell+7
    calls=0
    def test(target,limit):
        nonlocal calls,best
        if target==ell+7:
            sel=full
        else:
            sel=p.id()
            for c in card(list(g.values()),target,'atleast'): solver.add_clause([-sel]+c)
        deadline=min(end,monotonic()+limit)
        while monotonic()<deadline:
            timer=Timer(max(.005,deadline-monotonic()),solver.interrupt)
            timer.daemon=True
            timer.start()
            try: ok=solver.solve_limited(assumptions=[sel],expect_interrupt=True)
            finally:
                timer.cancel()
                timer.join()
                solver.clear_interrupt()
            calls+=1
            if ok is None: return '?'
            if not ok: return 'UNSAT'
            yes=set(z for z in solver.get_model() if z>0)
            arcs=[e for e in E if a[e] in yes]
            rows=[0]*14
            cols=[0]*14
            for i,j in arcs:
                rows[i]|=1<<j
                cols[j]|=1<<i
            assert [r.bit_count() for r in rows]==[4]*7+[5]*7
            assert [r.bit_count() for r in cols]==[5]*7+[4]*7
            bad=set()
            for s in deletions:
                live=ALL^s
                root=(live&-live).bit_length()-1
                for adj,rev in ((rows,False),(cols,True)):
                    b=reach(adj,root,live)
                    if b!=live:
                        c=live^b
                        bad.add((c,b) if rev else (b,c))
            G=nx.Graph()
            G.add_edges_from(e for e in arcs if e in g)
            cycles=nx.cycle_basis(G)
            if bad or cycles:
                for b,c in bad-cuts:
                    solver.add_clause([a[i,j] for i,j in E if b>>i&1 and c>>j&1])
                assert not bad&cuts
                cuts.update(bad)
                for cyc in cycles:
                    solver.add_clause([-a[max(i,j),min(i,j)] for i,j in zip(cyc,cyc[1:]+cyc[:1])])
                continue
            cert={}
            for u,v in arcs:
                rows[u]^=1<<v
                for s in deletions:
                    if not s & ((1<<u)|(1<<v)) and not reach(rows,u,ALL^s)>>v&1:
                        cert[u,v]=tuple(i for i in V if s>>i&1)
                        break
                rows[u]^=1<<v
            heavy={e:w for e,w in cert.items() if e in g}
            assert len(heavy)>=target and len(cert)==len(arcs)-(ell+7)+len(heavy)
            if len(heavy)>best:
                best=len(heavy)
                print("ATTAINED",ell,fixed,best,"rows",rows,"heavy witnesses",heavy,
                      "470 passed; total critical",len(cert),flush=True)
                if best==ell+7: print("FULL CERTIFICATE",cert,flush=True)
            return 'SAT'
        return '?'
    print("BEGIN ell/fixed",ell,fixed,"possible/forced heavy",len(g),sum(d[e]==1 for e in H),flush=True)
    for target,lim in [(2,8),(ell+7,15),(3,12),(4,10),(5,10),(6,8),(8,6),(10,6)]:
        if monotonic()>=end or target<=best or target>upper: continue
        res=test(target,lim)
        if res=='UNSAT': upper=min(upper,target-1)
        print("target",target,res,"interval",[best,upper],flush=True)
        if best==upper: break
    print("END",ell,fixed,"certified interval",[best,upper],"calls",calls,"strength cuts",len(cuts),flush=True)
    solver.delete()

for ell,fixed in ((4,True),(4,False),(5,False),(6,False)):
    experiment(ell,fixed,65)
```
