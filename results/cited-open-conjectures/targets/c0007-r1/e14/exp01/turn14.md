```python
from itertools import combinations as C, permutations, product
from collections import Counter, defaultdict
from functools import lru_cache
from threading import Timer
from time import monotonic
import networkx as nx
from pysat.solvers import Solver
from pysat.card import CardEnc, ITotalizer, EncType

start = monotonic()
deadline = start + 245
A = range(18)
Y = range(5)
ALL = (1<<18)-1
wings = sorted((int(x,16) for x in """
1eccc71fc0804068211c87cd018406200ff4139
1ecf9042488698260a1a124022d13cc490e11ed
1ecf904249309850c2189240239139c490e11cd
1ecf904249309850c2189240639039c490e11cf
1ecf904286489810e4c5122021b13d4488e10dd
1ecf9042864898260a1c126021d13cc488e10ed
1ecf914249309850c2189240239139c490e11cd
1ecf944249309850c2189240239139c490e11cd
1f4c766025188c5843088940139299c250e09cd
1fbc2128525386218a80079c072500e0396a01f
1fc45c2246478c230a80071c072500e0396a41f
1fc45c2246478c230a80071c072500e0796a01f
""".split()),key=lambda x:(x.bit_count(),x))

def bits(s):
    while s:
        b=s&-s
        yield b.bit_length()-1
        s^=b

def edges(n,h):
    return {p for j,p in enumerate(C(range(n),2)) if h>>j&1}

def rows(n,E):
    B=[0]*n
    for i,j in E:
        B[i]|=1<<j
        B[j]|=1<<i
    return B

def has_ap(B,order):
    D=H=0
    for t,v in enumerate(order):
        s=sum(1<<j for j in range(t) if B[v]>>order[j]&1)
        if (s&(s-1))&H:
            return True
        q=s&D
        if q:
            H|=s&((1<<(q.bit_length()-1))-1)
        D|=s
    return False

def bounded(g,ass,sec,conf=-1):
    sec=min(sec,deadline-monotonic())
    if sec<=0:
        return None
    t=Timer(sec,g.interrupt)
    t.daemon=True
    g.conf_budget(conf)
    t.start()
    try:
        return g.solve_limited(assumptions=ass,expect_interrupt=True)
    finally:
        t.cancel()
        t.join()
        g.clear_interrupt()

# Exactly classify the seven vertices common to every completion of each
# twin-neighbourhood shape, before solving even one 90-variable cut.
shapes=[]
for G in nx.graph_atlas_g():
    if len(G)!=5 or G.number_of_edges()==0 or nx.algorithms.clique.graph_clique_number(G)>=4 if hasattr(nx.algorithms.clique,"graph_clique_number") and len(G)==5 else False:
        pass
    if len(G)!=5 or not G.number_of_edges() or any(len(q)>=4 for q in nx.find_cliques(G)):
        continue
    E=edges(5,sum(1<<j for j,p in enumerate(C(Y,2)) if G.has_edge(*p)))
    bm=sum(1<<j for j,p in enumerate(C(Y,2)) if p in E)
    fixed=E|{(i,j) for i in Y for j in (5,6)}|{(5,6)}
    B=rows(7,fixed)
    orders=[p for p in permutations(range(7)) if p.index(5)<p.index(6) and not has_ap(B,p)]
    aut=[p for p in permutations(Y) if all(((i,j) in E)==(tuple(sorted((p[i],p[j]))) in E) for i,j in C(Y,2))]
    Q=[(p,5-k) for k in (2,3,4) for p in C(Y,k) if all(e not in E for e in C(p,2))]
    shapes.append((bm,E,aut,Q,orders))
print("seven-vertex exact order obstruction: 28 internal Y shapes by (internal edges, orderable)",
      sorted(Counter((len(E),bool(o)) for _,E,_,_,o in shapes).items()),flush=True)

redA=[]
trans=[]
for h in wings:
    E=edges(18,h)
    B=rows(18,E)
    F={r:[tuple(p) for p in C(A,r) if all(e not in E for e in C(p,2))] for r in (1,2,3)}
    redA.append(F)
    dp=bytearray(ALL+1)
    for m in range(1,ALL+1):
        bit=m&-m
        q=m^bit
        dp[m]=max(dp[q],1+dp[q&~B[bit.bit_length()-1]])
    assert dp[ALL]==3
    T={r:[m for m in range(ALL+1) if dp[ALL^m]<r and
          all(dp[(ALL^m)|(1<<i)]>=r for i in bits(m))] for r in (1,2,3)}
    trans.append(T)

@lru_cache(None)
def profiles(ea,bm,budget,tau):
    _,E,aut,Q,_=next(z for z in shapes if z[0]==bm)
    deg=[sum(i in e for e in E) for i in Y]
    w=[0]*5
    out=[]
    cap=66-ea
    def dfs(i,left):
        if i==5:
            v=tuple(w)
            if left==0 and all(sum(v[j] for j in p)>=tau[r-1] for p,r in Q) and all(v<=tuple(v[j] for j in p) for p in aut):
                out.append(v)
            return
        for t in range(max(4-deg[i],0,left-(4-i)*cap),min(cap,left)+1):
            w[i]=t
            dfs(i+1,left-t)
    dfs(0,budget-ea-11-len(E))
    return out

cases=[]
screen=Counter()
for g,h in enumerate(wings):
    tau=tuple(min(z.bit_count() for z in trans[g][r]) for r in (1,2,3))
    for bm,E,aut,Q,orders in shapes:
        for budget in (89,90):
            W=profiles(h.bit_count(),bm,budget,tau)
            screen[budget,"degree jobs"]+=len(W)
            if not orders:
                screen[budget,"unorderable seven-vertex jobs"]+=len(W)
            elif W:
                cases.append((len(W),g,bm,budget,W))
print("weight-profile screening",dict(screen),"remaining groups",len(cases),flush=True)

# Order queries are made under assumptions on all selected blue edges.
# An UNSAT assumption core gives a monotone forbidden subgraph, which
# also cuts other profiles. Its unrestricted order is certified again
# below whenever the core involves at most nine vertices.
P25=list(C(range(25),2))
def ordsolver():
    t={p:i+1 for i,p in enumerate(P25)}
    def lt(i,j):
        return t[i,j] if i<j else -t[j,i]
    S=Solver(name="g4")
    for a,b,c in C(range(25),3):
        S.add_clause([-lt(a,b),-lt(b,c),lt(a,c)])
        S.add_clause([lt(a,b),lt(b,c),-lt(a,c)])
    top=len(t)
    sel={}
    states={}
    for i,j in P25:
        top+=1
        sel[i,j]=top
        for a,b in ((i,j),(j,i)):
            for k in range(1,5):
                top+=1
                states[k,a,b]=top
            u=states[1,a,b]
            S.add_clause([-sel[i,j],-lt(a,b),u])
            S.add_clause([-u,sel[i,j]])
            S.add_clause([-u,lt(a,b)])
            for k in (2,3,4):
                S.add_clause([-states[k,a,b],u])
    for i in range(25):
        for j in range(25):
            if i==j:
                continue
            u=states[1,i,j]
            for v in range(25):
                if v in (i,j):
                    continue
                for k in (2,4):
                    S.add_clause([-states[k-1,v,j],-lt(v,i),-u,states[k,i,j]])
                S.add_clause([-states[2,i,v],-lt(j,v),-u,states[3,i,j]])
                S.add_clause([-states[4,i,v],-lt(j,v),-u])
    return S,t,sel,{v:p for p,v in sel.items()}

OS,ot,sel,rev=ordsolver()
blocks=[]
events=Counter()
examples=[]
def order_query(E):
    for K in blocks:
        if K<=E:
            events["old core reused"]+=1
            return False,K
    assumptions=[sel[p] for p in sorted(E)]
    ans=bounded(OS,assumptions,.9,20000)
    if ans is False:
        K=frozenset(rev[k] for k in OS.get_core())
        # Shrink large cores by vertices first; failed budgets do not certify.
        for v in sorted(set(i for p in K for i in p),key=lambda v:sum(v in p for p in K)):
            H=[sel[p] for p in K if v not in p]
            if len(H)<len(K) and bounded(OS,H,.07,1300) is False:
                K=frozenset(rev[k] for k in OS.get_core())
        blocks.append(K)
        V=sorted(set(i for p in K for i in p))
        events["new core"]+=1
        if len(V)<=9:
            B=rows(25,K)
            assert all(has_ap(B,p) for p in permutations(V))
            events["permutation-replayed core"]+=1
        if len(examples)<5:
            examples.append((len(V),len(K),hex(sum(1<<i for i,p in enumerate(P25) if p in K))))
        return False,K
    if ans:
        pos=set(x for x in OS.get_model() if x>0)
        seq=sorted(range(25),key=lambda j:sum((ot[i,j] in pos if i<j else ot[j,i] not in pos)
                                             for i in range(25) if i!=j))
        B=rows(25,E)
        nr=sum(all(not(B[i]>>j&1) for i,j in C(p,2)) for p in C(seq,5))
        na=sum(bool((B[a]&B[b])>>f&1 and (B[b]&B[c])>>e&1 and B[c]>>d&1)
               for a,b,c,d,e,f in C(seq,6))
        assert nr==na==0
        mask=sum(1<<k for k,(i,j) in enumerate(P25) if not(B[seq[i]]>>seq[j]&1))
        print("WITNESS red mask",hex(mask),"blue edges",len(E),"red K5 / ordered blue AP6",nr,na,flush=True)
        return True,seq
    return None,None

def solve_group(g,bm,e,W):
    _,EY,aut,Q,_=next(z for z in shapes if z[0]==bm)
    fixed=edges(18,wings[g])|{(18+i,18+j) for i,j in EY}|{(23,24)}|{(18+i,j) for i in Y for j in (23,24)}
    X={(a,18+i):18*i+a+1 for i in Y for a in A}
    IX={x:p for p,x in X.items()}
    T=trans[g]
    cls=[tuple(X[a,18+i] for a in p for i in q) for q,r in Q for p in redA[g][r]]
    by={x:[] for x in IX}
    for c in cls:
        for x in c:
            by[x].append(c)
    top=90
    with Solver(name="g4",bootstrap_with=cls) as S:
        # Each A-vertex of degree five must receive a cut edge.
        BA=rows(18,edges(18,wings[g]))
        for a in A:
            if BA[a].bit_count()==5:
                S.add_clause([X[a,18+i] for i in Y])
        rhs={}
        for i in Y:
            row=[X[a,18+i] for a in A]
            for sign in (-1,1):
                tt=ITotalizer(lits=[sign*z for z in row],ubound=17,top_id=top)
                S.append_formula(tt.cnf.clauses)
                rhs[i,sign]=list(tt.rhs)
                top=tt.top_id
                tt.delete()
        # Support choices strengthen the rectangle CNF. A selected
        # transversal is not required itself to be private or unique.
        choices={}
        for q,r in Q:
            L=[]
            for h in T[r]:
                top+=1
                L.append((top,h.bit_count()))
                for a in bits(h):
                    S.add_clause([-top]+[X[a,18+i] for i in q])
            choices[q]=L
            S.add_clause([v for v,_ in L])
        added=set()
        def add_core(K):
            if K not in added and K<=fixed|X.keys():
                S.add_clause([-X[p] for p in K if p not in fixed])
                added.add(K)
        for K in blocks:
            add_core(K)
        status=Counter()
        for w in W:
            if monotonic()>deadline:
                break
            ass=[]
            for i,k in enumerate(w):
                if k<18:
                    ass.append(-rhs[i,1][k])
                if k>0:
                    ass.append(-rhs[i,-1][18-k])
            for q,L in choices.items():
                maxsize=sum(w[i] for i in q)
                ass.extend(-v for v,k in L if k>maxsize)
            for it in range(40):
                ans=bounded(S,ass,.15,3500)
                if ans is False:
                    status["exhausted"]+=1
                    break
                if ans is None:
                    status["cut timeout"]+=1
                    break
                H={v for v in S.get_model() if 1<=v<=90}
                assert len(H)==e-len(fixed) and all(any(x in H for x in c) for c in cls)
                for x in sorted(H):
                    if all(any(y!=x and y in H for y in c) for c in by[x]):
                        H.remove(x)
                if len(H)<e-len(fixed):
                    # Within this exact budget no strict supergraph can be minimal.
                    S.add_clause([-x for x in sorted(H)])
                    events["strict supersets of K5 blocker cut"]+=1
                    continue
                E=fixed|{IX[x] for x in H}
                B=rows(25,E)
                R=[((1<<25)-1)^b^(1<<i) for i,b in enumerate(B)]
                d=[b.bit_count() for b in B]
                d6=sum(1<<i for i,x in enumerate(d) if x==6)
                ok=min(d)>=6 and all(B[i]&d6 for i in bits(d6))
                if ok:
                    for i in bits(d6):
                        ea=sum((B[j]&R[i]).bit_count() for j in bits(R[i]))//2
                        if not 58<=ea<=e-29:
                            ok=False
                            break
                if ok:
                    for i,j in fixed:
                        common=R[i]&R[j]
                        if not any((R[a]&R[b]&common) for a,b in C(bits(common),2) if R[a]>>b&1):
                            ok=False
                            break
                if not ok:
                    events["local minimal blocker rejected structurally"]+=1
                    S.add_clause([-x for x in sorted(H)])
                    continue
                events["order queries on globally minimal blockers"]+=1
                ans,cert=order_query(E)
                if ans is True:
                    raise SystemExit
                if ans is False:
                    add_core(cert)
                    continue
                status["order unresolved"]+=1
                break
            else:
                status["iteration cap"]+=1
        return status

summary=defaultdict(Counter)
donegroups=Counter()
# Work across every surviving shape before revisiting another wing with it.
cases.sort(key=lambda t:(t[0],t[1],t[2],t[3]))
layers=defaultdict(list)
for z in cases:
    layers[z[2],z[3]].append(z)
queue=[L[i] for i in range(max(map(len,layers.values()))) for L in layers.values() if i<len(L)]
for num,(_,g,bm,e,W) in enumerate(queue):
    if monotonic()>deadline:
        break
    status=solve_group(g,bm,e,W)
    summary[e].update(status)
    if status["exhausted"]==len(W):
        donegroups[e]+=1
    if num in (0,19,79) or monotonic()>deadline:
        print("group",num,"outcomes",dict(summary),"events",dict(events),flush=True)
OS.delete()
print("twin branch (catalogued 18-wings only):",dict(summary),"fully exhausted surviving groups",dict(donegroups),
      "of",dict(Counter(z[3] for z in cases)),"events",dict(events),
      "first order obstructions (vertices, edges, 25-label BLUE mask)",examples,
      "sec",round(monotonic()-start,2))
```
