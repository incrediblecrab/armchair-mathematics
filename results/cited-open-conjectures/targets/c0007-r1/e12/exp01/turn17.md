```python
from itertools import combinations, combinations_with_replacement, permutations
from collections import Counter
from functools import lru_cache
from time import monotonic
import networkx as nx
from pysat.card import CardEnc, EncType
from pysat.formula import IDPool
from pysat.solvers import Solver

# Sweep the still-open s=27,28 profiles. Pin a whole rooted 12-set IF
# supplied by the profile; do not require one. All six pair neighbourhoods
# use the same edge variables. Screen at <=90 first, then <=89. A SAT
# result below is a relaxation, never a Ramsey witness.
start=monotonic()
masks=(1,2,4,8,3,5,9,6,10,12,7,11,13,14,15)
pairs=list(combinations(range(4),2))
P4=[tuple(masks.index(sum(1<<p[i] for i in range(4) if m>>i&1)) for m in masks)
    for p in permutations(range(4))]
floors=[
 [0,0,0,1,2,4,6,9],[0,0,1,2,4,6,9,12],[0,0,1,3,5,8,11],[0,0,1,3,6,9,16],[0,0,1,3,6,13],
 [0,1,2,4,6,9,12],[0,1,3,5,8,11,15],[0,1,3,6,9,13],[0,1,3,6,10],
 [0,2,4,7,10,14],[0,2,5,8,12,19],[0,2,5,10,17],
 [0,3,6,12,18],[0,3,9,15],[0,7,13]]
fl=dict(zip(combinations_with_replacement(range(5),2),floors))
@lru_cache(None)
def comp(n,k):
    if k==1:return ((n,),)
    return tuple((i,)+u for i in range(n+1) for u in comp(n-i,k-1))
def profiles(s):
    out=[]
    for x in combinations_with_replacement(range(5),4):
        stab=[p for p in P4 if all(x[p[i]]==x[i] for i in range(4))]
        for q in range((s-26-(16-sum(x)))//2+1):
            u=s-26-(16-sum(x))-2*q
            for tr in comp(u,4):
                for db in comp(21-sum(x)-u-q,6):
                    z=x+db+tr+(q,)
                    if any(tuple(z[k] for k in p[4:])<z[4:] for p in stab[1:]):continue
                    d=tuple(sum(v for v,m in zip(z,masks) if m>>i&1) for i in range(4))
                    if min(d)<6:continue
                    if any(t>=len(fl[x[i],x[j]]) for (i,j),t in zip(pairs,db)):continue
                    out.append((z,d))
    return out

R=[]
for m in (0x55295ebb415c780,0x55295ebbc11c780,0x55295ebbc15c780,0x5aa8aaafc156780,0x115295ebba15c680):
    g=nx.Graph()
    g.add_nodes_from(range(12))
    g.add_edges_from(p for i,p in enumerate(combinations(range(12),2)) if m>>i&1)
    aut=list(nx.isomorphism.GraphMatcher(g,g).isomorphisms_iter())
    R.append((g,aut))
@lru_cache(None)
def templates(a,b):
    # Local labels: root i, its a singleton vertices, root j, its b
    # singleton vertices, followed by the doubles. Orbits of ordered roots.
    out=[]
    for g,aut in R:
        for i in g:
            for j in g[i]:
                if len(g[j])!=a+1 or len(g[i])!=b+1:continue
                if (i,j)!=min((p[i],p[j]) for p in aut):continue
                x=sorted(set(g[j])-{i});y=sorted(set(g[i])-{j})
                o=[i]+x+[j]+y+sorted(set(g)-{i,j}-set(x)-set(y))
                assert len(o)==12
                out.append(tuple(not g.has_edge(o[u],o[v]) for u,v in combinations(range(12),2)))
    return out

V=range(25)
ep=list(combinations(V,2))
idx={p:k for k,p in enumerate(ep)}
five=[[idx[p] for p in combinations(t,2)] for t in combinations(V,5)]
four=list(combinations(V,4))
sixpath=[((a,f),(b,f),(b,e),(c,e),(c,d)) for a,b,c,d,e,f in combinations(V,6)]
def cap(n):return min(n*(n-1)//2,4*n-10) if n>=5 else n*(n-1)//2
F=10**8
def build(z,d):
    pool=IDPool(); C=[];X={};gs=[];typ=[0]*4
    for m,c in zip(masks,z):
        gs.append(list(range(len(typ),len(typ)+c)));typ.extend([m]*c)
    assert len(typ)==25
    for i,j in ep:
        if i<4:x=F if j>=4 and typ[j]>>i&1 else -F
        elif typ[i]==typ[j] and typ[i].bit_count()==1:x=F
        else:x=pool.id()
        X[i,j]=X[j,i]=x
    def add(ls):
        if F in ls:return
        C.append([x for x in ls if x!=-F])
    def card(ls,k,lower=False,gate=F):
        k-=ls.count(F);v=[x for x in ls if abs(x)!=F]
        if (lower and k<=0) or (not lower and k>=len(v)):return
        if (lower and k>len(v)) or (not lower and k<0):
            add([-gate]);return
        cs=(CardEnc.atleast if lower else CardEnc.atmost)(v,bound=k,vpool=pool,encoding=EncType.seqcounter).clauses
        C.extend(cs if gate==F else [[-gate]+c for c in cs])
    xs=[X[p] for p in ep]
    # Subsumption is worthwhile: one or more anchor vertices often shorten K5 clauses.
    base={tuple(xs[k] for k in row if xs[k]!=-F) for row in five if all(xs[k]!=F for k in row)}
    C.extend(map(list,base))
    def internal(t):return [X[p] for p in combinations(t,2)]
    rootpairs=[];pin=None
    for k,(i,j) in enumerate(pairs):
        t=[i]+gs[i]+[j]+gs[j]+gs[4+k]
        local=[X[p] for p in combinations(t,2) if abs(X[p])!=F]
        rootpairs.append((t,local,fl[z[i],z[j]][z[k+4]]))
        if len(t)==12 and pin is None:pin=(k,i,j,t)
        card(internal(t),cap(len(t)))
        for v in t:card([X[v,u] for u in t if u!=v],len(t)-6,True)
        # An exterior vertex can be inserted in the induced order only if
        # the union still satisfies its ordered AP6-free edge cap.
        if len(t)>=10:
            for v in set(V)-set(t):
                card(internal(t)+[X[v,u] for u in t],cap(len(t)+1))
    pinned=set()
    if pin:
        k,i,j,t=pin
        ps=templates(z[i],z[j])
        tags=[pool.id() for _ in ps];C.append(tags)
        for tag,bs in zip(tags,ps):
            for e,blue in zip(combinations(t,2),bs):add([-tag,X[e] if blue else -X[e]])
        pinned.update((i,j,k+4))
    # Symmetry only in classes left completely free by the chosen template.
    for k,grp in enumerate(gs):
        if k in pinned:continue
        for u,v in zip(grp,grp[1:]):
            prefix=F
            for w in V:
                if w in grp:continue
                x,y=X[u,w],X[v,w]
                if x==y:continue
                add([-prefix,-x,y])
                t=pool.id();add([-prefix,-x,-y,t]);add([-prefix,x,y,t]);prefix=t
    for i in range(4):
        t=[j for j in V if i!=j and X[i,j]==-F]
        card(internal(t),cap(len(t)))
        if len(t)==18:
            card(internal(t),58,True);card(internal(t),61)
    # Cardinality gates h[v,k] mean global blue degree >=k. Use these
    # also for exact separation of K4s cheaper than the chosen anchor.
    H={}
    ss=sum(d)
    for v in V:
        ls=[X[u,v] for u in V if u!=v]
        mn=d[v] if v<4 else (d[typ[v].bit_length()-1] if typ[v].bit_count()==1 else 6)
        card(ls,mn,True)
        for k in range(7,ss-18+1):
            if k<=mn:H[v,k]=F
            elif v<4:H[v,k]=-F
            else:
                h=pool.id();H[v,k]=h
                card(ls,k,True,h);card(ls,k-1,False,-h)
    for v in V:
        alts=[H[v,7]]
        for u in V:
            if u==v or X[u,v]==-F or H[u,7]==F:continue
            if X[u,v]==F:alts.append(-H[u,7]);continue
            t=pool.id();alts.append(t);add([-t,-H[u,7]]);add([-t,X[u,v]])
        add(alts)

    # Disjoint residual accounting, with independently enforced lower
    # bounds. A forward totalizer suffices for upper bounds on paid bits.
    from pysat.card import ITotalizer
    used=set(); paid=[];fixed=xs.count(F)
    minimum=fixed+sum(f for t,es,f in rootpairs)
    slack=90-minimum
    for t,es,f in rootpairs:
        assert not used.intersection(es);used.update(es)
        if not es:continue
        if not f:paid.extend(es);continue
        card(es,f,True)
        with ITotalizer(lits=es,ubound=min(len(es)-1,f+slack),top_id=pool.top) as enc:
            pool.top=enc.top_id
            C.extend(enc.cnf.clauses)
            # If a group exceeds f+slack it alone rules out either budget.
            if len(enc.rhs)>f+slack:C.append([-enc.rhs[f+slack]])
            paid.extend(enc.rhs[f:f+slack])
    paid.extend(x for x in xs if abs(x)!=F and x not in used)
    tag=pool.id()
    card(paid,slack);card(paid,slack-1,False,-tag)
    return C,X,H,tag,minimum

def bluesixes(A):
    def rec(m,t,k):
        if not k:yield t;return
        while m.bit_count()>=k:
            l=m&-m;m^=l;v=l.bit_length()-1
            yield from rec(m&A[v],t+(v,),k-1)
    return rec((1<<25)-1,(),6)

alljobs={s:profiles(s) for s in (27,28)}
assert [len(x) for x in alljobs.values()]==[29,177]
for s in (27,28):
    counts=Counter();examples={};begin=monotonic()
    stop=start+(99 if s==27 else 260)
    for j,(z,d) in enumerate(alljobs[s]):
        if monotonic()>stop:break
        C,X,H,tag,floor=build(z,d)
        with Solver(name="cadical195",bootstrap_with=C) as S:
            excluded=False
            for E in (90,89):
                if excluded:
                    counts[E,"UNSAT"]+=1;continue
                status="UNKNOWN"
                for rep in range(12):
                    S.conf_budget(1800 if s==27 else 750)
                    ans=S.solve_limited(assumptions=[tag if E==90 else -tag])
                    if ans is None:break
                    if not ans:
                        excluded=True;status="UNSAT";break
                    pos={v for v in S.get_model() if v>0}
                    A=[sum(1<<u for u in V if v!=u and (X[v,u]==F or X[v,u] in pos)) for v in V]
                    deg=[a.bit_count() for a in A]
                    assert sum(deg)//2<=E
                    bb=list(bluesixes(A))
                    cuts=[]
                    for t in bb:cuts.append([-X[p] for p in combinations(t,2) if X[p]!=F])
                    for t in four:
                        if sum(deg[v] for v in t)>=s:continue
                        if any(A[u]>>v&1 for u,v in combinations(t,2)):continue
                        c=[X[p] for p in combinations(t,2) if X[p]!=-F]
                        c.extend(H[v,deg[v]+1] for v in t)
                        cuts.append([x for x in c if x!=-F])
                    if cuts:
                        for c in cuts:S.add_clause(c)
                        continue
                    assert not any(all(not(A[u]>>v&1) for u,v in combinations(t,2)) for t in combinations(V,5))
                    # This given label order is only one possible order.
                    ap=sum(all(A[u]>>v&1 for u,v in path) for path in sixpath)
                    if ap==0:
                        print("VERIFIED at 25 vertices",sum(deg)//2,"red K5 0/53130 blue AP6 0/177100",
                              "blue rows",*[hex(a) for a in A],flush=True)
                        raise SystemExit
                    status="unordered model"
                    examples.setdefault(E,(j,z,floor,sum(deg)//2,ap))
                    break
                counts[E,status]+=1
    print("minimum s",s,"total profiles",len(alljobs[s]),"attempted",sum(n for (e,k),n in counts.items() if e==90),
          "cumulative budget/status",dict(counts),"first relaxation models (index,profile,floor,E,AP6 in label order)",
          examples,"seconds",round(monotonic()-begin,1),flush=True)
```
