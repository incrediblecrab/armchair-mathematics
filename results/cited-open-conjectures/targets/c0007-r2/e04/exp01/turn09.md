```python
from itertools import combinations as C, permutations
from collections import Counter
from functools import cache
from time import monotonic
from threading import Timer
import networkx as nx
from networkx.algorithms.isomorphism import GraphMatcher
from pysat.solvers import Solver
from pysat.card import CardEnc, EncType
from pysat.formula import IDPool

# Finish the unrestricted 12+12+1 test, without requiring the four roots
# to have degree 17. First enforce that each 12-side and z admit a common
# order. For surviving pairs solve for the cross edges AND the global order.
start=monotonic()
V=range(12)
E=list(C(V,2))
idx={e:k for k,e in enumerate(E)}
F=4095
cores=[int(s,16) for s in (
    '55295ebb415c780','55295ebbc11c780','55295ebbc15c780',
    '5aa8aaafc156780','115295ebba15c680')]
def graph(m):
    g=nx.empty_graph(12)
    g.add_edges_from(e for k,e in enumerate(E) if m>>k&1)
    return g
graphs=list(map(graph,cores))
def tr(m,p):
    return sum(1<<p[v] for v in V if m>>v&1)
def ev(i,j):
    return 1+idx[min(i,j),max(i,j)]

cnf=[[-ev(a,b),-ev(b,c),-ev(a,c)] for a,b,c in C(V,3)]
cnf += [[ev(a,f),ev(b,f),ev(b,e),ev(c,e),ev(c,d)] for a,b,c,d,e,f in C(V,6)]
cat=[]
with Solver(name='g4',bootstrap_with=cnf) as s:
    while s.solve():
        m=sum(1<<k for k,x in enumerate(s.get_model()[:66]) if x>0)
        cat.append(m)
        s.add_clause([-(k+1) if m>>k&1 else k+1 for k in range(66)])
assert len(cat)==301

contains=[sum(1<<m for m in range(4096) if m>>i&1) for i in V]
patterns=[]
for T in C(V,5):
    for j in range(6):
        w=T[:j]+(-1,)+T[j:]
        path=[w[i] for i in (0,5,1,4,2,3)]
        core,bad=0,(1<<4096)-1
        for a,b in zip(path,path[1:]):
            if min(a,b)<0: bad &= contains[max(a,b)]
            else: core |= 1<<(ev(a,b)-1)
        patterns.append((core,bad,0 if j==0 else T[j-1]+1,
                         13 if j==5 else T[j]+1))
att=[set() for _ in cores]
for h in cat:
    g=graph(h)
    for ix,G in enumerate(graphs):
        p=next(GraphMatcher(g,G).isomorphisms_iter(),None)
        if p is not None: break
    assert p is not None
    forbidden=[0]*13
    for core,bad,lo,hi in patterns:
        if not core&h:
            for j in range(lo,hi): forbidden[j]|=bad
    bad=(1<<4096)-1
    for a in forbidden: bad&=a
    ok=((1<<4096)-1)^bad
    while ok:
        bit=ok&-ok
        att[ix].add(tr(bit.bit_length()-1,p))
        ok-=bit

states=[]
for ix,g in enumerate(graphs):
    aut=list(GraphMatcher(g,g).isomorphisms_iter())
    seen=set()
    N=[sum(1<<w for w in g[v]) for v in V]
    @cache
    def alpha(S):
        if not S: return 0
        b=S&-S
        return max(alpha(S-b),1+alpha((S-b)&~N[b.bit_length()-1]))
    allowed=0
    for m in sorted(att[ix]):
        if m in seen: continue
        orb={tr(m,p) for p in aut}
        seen|=orb
        allowed+=len(orb)
        m=min(orb)
        base=tuple(max(0,len(g[v])-4-(m>>v&1)) for v in V)
        surplus=sum(max(0,4-len(g[v])+(m>>v&1)) for v in V)
        if surplus>5: continue
        R=F^m
        tau=R.bit_count()-alpha(R)
        assert tau<8 and alpha(m)<=4
        edges=tuple((u,v) for u,v in g.edges if R>>u&1 and R>>v&1)
        @cache
        def lb(w,t):
            total=sum(w)
            if total>9: return 10
            gap,i,j=max(((t-w[i]-w[j],i,j) for i,j in edges),default=(0,0,0))
            if gap<=0: return total
            if gap+total>9: return 10
            best=10
            for x in range(gap+1):
                q=list(w); q[i]+=x; q[j]+=gap-x
                best=min(best,lb(tuple(q),t))
                if best==total+gap: break
            return best
        lower=tuple(lb(base,t) for t in range(8))
        states.append((ix,m,66-g.number_of_edges(),m.bit_count(),tau,base,surplus,edges,lower))
        lb.cache_clear()
    assert allowed==[748,771,1398,761,717][ix]
    print("core",ix,"locally orderable z masks",allowed,
          "marked states after degree test",sum(x[0]==ix for x in states),flush=True)

passes=[]
for i,x in enumerate(states):
    for j in range(i+1):
        y=states[j]
        dz=x[3]+y[3]
        if not 7<=dz<=12: continue
        for b in (88,89,90):
            c=b-x[2]-y[2]-dz
            if c<max(x[8][y[4]],y[8][x[4]]): continue
            if x[6]+y[6]+dz-7>2*b-175: continue
            if min(2*x[2]+x[3]+c,2*y[2]+y[3]+c)<84: continue
            passes.append((i,j,b,c))
print("locally orderable pairs passing cover and degree bounds:",
      sorted(Counter(b for _,_,b,_ in passes).items()),flush=True)

W=range(25)
P=list(C(W,2))
def key(i,j): return (min(i,j),max(i,j))
def cross(i,j): return 1+12*i+j
def var(e): return cross(e[0],e[1]-12)

def order_test(fixed,chosen,secs):
    # Assumptions only activate cross edges. An UNSAT core therefore rules
    # out every cross matrix containing the returned subset of edges.
    B=fixed|chosen
    pool=IDPool(start_from=145)
    L={e:pool.id() for e in P}
    def lt(i,j): return L[i,j] if i<j else -L[j,i]
    clauses=[]
    for a,b,c in C(W,3):
        clauses.extend([[-lt(a,b),-lt(b,c),lt(a,c)],[lt(a,b),lt(b,c),-lt(a,c)]])
    reached={(t,e):pool.id() for t in (1,2,3) for e in B}
    nb=[[] for _ in W]
    for a,b in B: nb[a].append(b); nb[b].append(a)
    for v in W:
        for x,y in permutations(nb[v],2):
            outer,inner=key(x,v),key(y,v)
            for t in (1,2,3,4):
                cl=[-lt(x,y),-lt(y,v)] if t%2 else [-lt(v,y),-lt(y,x)]
                if t>1: cl.append(-reached[t-1,outer])
                elif outer in chosen: cl.append(-var(outer))
                if inner in chosen: cl.append(-var(inner))
                if t<4: cl.append(reached[t,inner])
                clauses.append(cl)
    with Solver(name='g4',bootstrap_with=clauses) as s:
        timer=Timer(secs,s.interrupt); timer.start()
        try:
            ans=s.solve_limited(assumptions=sorted(map(var,chosen)),expect_interrupt=True)
        finally:
            timer.cancel(); timer.join()
        if ans is False: return False,[-q for q in (s.get_core() or [])]
        if ans is None: return None,None
        pos=set(s.get_model())
        order=sorted(W,key=lambda j:sum(lt(i,j) in pos for i in W if i!=j))
        return True,order

status=Counter()
graphs_tested=0
for i,j,b,c in passes:
    if monotonic()-start>260: break
    x,y=states[i],states[j]
    fixed=set()
    for off,u in ((0,x),(12,y)):
        h=cores[u[0]]
        fixed.update((off+a,off+d) for k,(a,d) in enumerate(E) if not h>>k&1)
        fixed.update((off+v,24) for v in V if u[1]>>v&1)
    clauses=[[cross(a,v),cross(a,w),cross(d,v),cross(d,w)]
             for a,d in x[7] for v,w in y[7]]
    for v in V:
        if x[5][v]: clauses.append([cross(v,w) for w in V])
        if y[5][v]: clauses.append([cross(w,v) for w in V])
    clauses+=CardEnc.equals(list(range(1,145)),bound=c,top_id=144,
                            encoding=EncType.seqcounter).clauses
    with Solver(name='g4',bootstrap_with=clauses) as s:
        tested=0
        while monotonic()-start<265:
            if not s.solve():
                status[b,'UNSAT-order' if tested else 'UNSAT-cross']+=1
                break
            model=set(s.get_model())
            chosen={(v,12+w) for v in V for w in V if cross(v,w) in model}
            assert len(chosen)==c
            ans,obj=order_test(fixed,chosen,min(8,max(1,265-(monotonic()-start))))
            tested+=1
            graphs_tested+=1
            if ans is None:
                status[b,'unknown']+=1
                break
            if ans is False:
                s.add_clause(obj)
                continue
            B=fixed|chosen
            red={e for e in P if key(obj[e[0]],obj[e[1]]) not in B}
            k5=sum(all(e in red for e in C(T,2)) for T in C(W,5))
            ap=sum(all(e not in red for e in ((a,f),(b,f),(b,e),(u,e),(u,d)))
                   for a,b,u,d,e,f in C(W,6))
            ds=[sum(v in e for e in red) for v in W]
            assert (k5,ap,len(red),max(ds))==(0,0,300-b,17)
            print("WITNESS",hex(sum(1<<k for k,e in enumerate(P) if e in red)),
                  "red",len(red),"max red degree",max(ds),"red K5",k5,"blue AP6",ap,flush=True)
            raise SystemExit
        else: status[b,'unknown']+=1
print("exact full pairs",dict(sorted(status.items())),"cross matrices order-tested",graphs_tested,
      "unprocessed",len(passes)-sum(status.values()),"seconds",round(monotonic()-start,2))
```
