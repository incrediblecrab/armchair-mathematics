```python
from itertools import combinations as C, permutations
from collections import Counter
from functools import cache
from threading import Timer
from time import monotonic
import networkx as nx
from networkx.algorithms.isomorphism import GraphMatcher
from pysat.solvers import Solver
from pysat.card import CardEnc, EncType, ITotalizer
from pysat.formula import IDPool

# Complete the graph variables around a fixed 12-vertex common-red core.
# Unlike a split into two sides, this retains all 13 remaining vertices.
ts = {
    1:"111122223344448888cde", 5:"111122223344448889cce",
    10:"11112222334444889accc", 13:"11112222334445888accc",
}
H = [int(s,16) for s in ("55295ebb415c780","55295ebbc11c780",
     "55295ebbc15c780","5aa8aaafc156780","115295ebba15c680")]
X=range(12)
Y=range(12,25)
V=range(25)
P=list(C(V,2))
EX=list(C(X,2))
eid={e:k+1 for k,e in enumerate(P)}
def e(i,j): return eid[min(i,j),max(i,j)]
def graph(mask):
    G=nx.empty_graph(12)
    G.add_edges_from(p for i,p in enumerate(EX) if mask>>i&1)
    return G
graphs=list(map(graph,H))

# Recover the downward-closed family of orderable blue attachments of one
# external vertex. Its minimal nonmembers give short all-negative clauses.
ev={p:k+1 for k,p in enumerate(EX)}
F=[[-ev[a,b],-ev[a,c],-ev[b,c]] for a,b,c in C(X,3)]
F += [[ev[a,f],ev[b,f],ev[b,h],ev[c,h],ev[c,d]] for a,b,c,d,h,f in C(X,6)]
contains=[sum(1<<m for m in range(4096) if m>>v&1) for v in X]
patterns=[]
for T in C(X,5):
    for j in range(6):
        w=T[:j]+(-1,)+T[j:]
        path=[w[i] for i in (0,5,1,4,2,3)]
        core,bad=0,(1<<4096)-1
        for a,b in zip(path,path[1:]):
            if min(a,b)<0: bad &= contains[max(a,b)]
            else: core |= 1<<(ev[tuple(sorted((a,b)))]-1)
        patterns.append((core,bad,0 if j==0 else T[j-1]+1,13 if j==5 else T[j]+1))
def trans(m,p): return sum(1<<p[u] for u in X if m>>u&1)
aut=[list(GraphMatcher(g,g).isomorphisms_iter()) for g in graphs]
allowed=[set() for h in H]
with Solver(name='g4',bootstrap_with=F) as s:
    while s.solve():
        m=sum(1<<k for k,q in enumerate(s.get_model()[:66]) if q>0)
        s.add_clause([-(k+1) if m>>k&1 else k+1 for k in range(66)])
        g=graph(m)
        for ix,G in enumerate(graphs):
            p=next(GraphMatcher(g,G).isomorphisms_iter(),None)
            if p is not None: break
        assert p is not None
        bad=[0]*13
        for core,ban,lo,hi in patterns:
            if not core&m:
                for j in range(lo,hi): bad[j]|=ban
        total=(1<<4096)-1
        for a in bad: total &= a
        good=((1<<4096)-1)^total
        while good:
            b=good&-good
            allowed[ix].add(trans(b.bit_length()-1,p))
            good-=b
for ix in range(5):
    old=allowed[ix]
    seen=set()
    for m in old:
        if m not in seen:
            seen.update(trans(m,p) for p in aut[ix])
    allowed[ix]=seen
assert list(map(len,allowed))==[748,771,1398,761,717]
bans=[[tuple(i for i in X if m>>i&1) for m in range(1,4096)
       if m not in A and all((m^(1<<i)) in A for i in X if m>>i&1)] for A in allowed]
print("minimal forbidden attachment counts",list(map(len,bans)),flush=True)

def cases(t):
    for a,b in C(range(4),2):
        k=(1<<a)|(1<<b)
        if sum(m&k==m for m in t)==10: break
    else: raise AssertionError
    c,d=sorted(set(range(4))-{a,b})
    outside=[m for m in t if m&~k]
    assert len(outside)==11
    for ix,G in enumerate(graphs):
        seen=set()
        for u,v in permutations(X,2):
            if (u,v) in seen or not G.has_edge(u,v): continue
            seen.update((p[u],p[v]) for p in aut[ix])
            masks=[(int(not G.has_edge(w,u))<<a)|(int(not G.has_edge(w,v))<<b)
                   for w in X if w not in (u,v)]
            if sorted(masks)!=sorted(m for m in t if m&k==m): continue
            roots={u:a,v:b,12:c,13:d}
            typ=dict(zip((w for w in X if w not in roots),masks))
            typ.update(dict(zip(range(14,25),outside)))
            fixed={}
            for i,j in P:
                if j<12:
                    val=not G.has_edge(i,j)
                elif i in roots and j in roots:
                    val=False
                elif i in roots:
                    val=bool(typ[j]>>roots[i]&1)
                elif j in roots:
                    val=bool(typ[i]>>roots[j]&1)
                elif typ[i]==typ[j] and typ[i].bit_count()==1:
                    val=True
                else: continue
                fixed[e(i,j)]=val
            yield ix,u,v,roots,typ,fixed

def formula(ix,roots,typ,fixed):
    p=IDPool(start_from=301)
    f=[]
    def clause(lits):
        out=[]
        for q in lits:
            if abs(q) in fixed:
                if fixed[abs(q)]==(q>0): return
            else: out.append(q)
        f.append(out)
    def atmost(ls,k):
        if k<0: f.append([])
        elif k<len(ls): f.extend(CardEnc.atmost(ls,k,vpool=p,encoding=EncType.seqcounter).clauses)
    excess=[]
    for i in V:
        es=[e(i,j) for j in V if i!=j]
        ls=[z for z in es if z not in fixed]
        need=7-sum(fixed.get(z,False) for z in es)
        if i in roots:
            assert need==0 and not ls
            continue
        if need>len(ls):
            f.append([]); continue
        if need>0: atmost([-z for z in ls],len(ls)-need)
        if need<0:
            # fixed excess is represented by literal true units.
            for j in range(-need):
                q=p.id(); f.append([q]); excess.append(q)
        if ls:
            with ITotalizer(lits=ls,ubound=min(len(ls),max(0,need+5)),top_id=p.top) as tot:
                p.top=tot.top_id
                f.extend(tot.cnf.clauses)
                excess.extend(tot.rhs[max(0,need):max(0,need+5)])
                if 0<=need+5<len(tot.rhs): f.append([-tot.rhs[need+5]])
    atmost(excess,5)
    for y in Y:
        for B in bans[ix]: clause([-e(x,y) for x in B])
    # By the unrestricted 12+12+1 exclusion, every Y-{v} has a red triangle.
    triangles=[]
    for T in C(Y,3):
        es=[e(i,j) for i,j in C(T,2)]
        if any(fixed.get(z,False) for z in es): continue
        q=p.id(); triangles.append((T,q))
        for z in es: clause([-q,-z])
    for y in Y: f.append([q for T,q in triangles if y not in T])
    # If two vertices form a red edge of X, their external blue neighbours
    # cover at least two distinct vertices of Y; neither of the red roots
    # outside X can be one of them.
    for i,j in graphs[ix].edges:
        for y in range(14,25):
            clause([e(w,z) for w in (i,j) for z in range(14,25) if z!=y])
    # No red K5, omitting 3+ vertices in X since X is red-triangle-free.
    for k in range(3):
        for A in C(X,k):
            for B in C(Y,5-k):
                clause([e(i,j) for i,j in C(A+B,2)])
    # Blue K6s with zero or one vertex in X; larger ones will also be
    # rejected by the exact global order test.
    for T in C(Y,6): clause([-e(i,j) for i,j in C(T,2)])
    for T in C(Y,5):
        for x in X: clause([-e(i,j) for i,j in C((x,)+T,2)])
    # Lex leaders only among external vertices of identical root type.
    for i in range(14,24):
        j=i+1
        if typ[i]!=typ[j]: continue
        prev=[]
        for w in V:
            if w in (i,j): continue
            a,b=e(i,w),e(j,w)
            if a in fixed and b in fixed and fixed[a]==fixed[b]: continue
            q=p.id()
            for cl in (prev+[-a,b],prev+[a,b,q],prev+[-a,-b,q]): clause(cl)
            prev=[-q]
    return f

def timed(s,secs,ass=()):
    clock=Timer(secs,s.interrupt); clock.start()
    try: return s.solve_limited(assumptions=list(ass),expect_interrupt=True)
    finally:
        clock.cancel(); clock.join(); s.clear_interrupt()

def order_test(B,fixed,secs):
    pool=IDPool(start_from=301)
    L={q:pool.id() for q in range(1,301)}
    def lt(i,j): return L[e(i,j)] if i<j else -L[e(i,j)]
    f=[]
    for i,j,k in C(V,3):
        f.extend([[-lt(i,j),-lt(j,k),lt(i,k)],[lt(i,j),lt(j,k),-lt(i,k)]])
    r={(t,z):pool.id() for z in B for t in (1,2,3)}
    for v in V:
        nb=[w for w in V if w!=v and e(v,w) in B]
        for x,y in permutations(nb,2):
            a,b=e(x,v),e(y,v)
            for t in (1,2,3,4):
                cl=[-lt(x,y),-lt(y,v)] if t%2 else [-lt(v,y),-lt(y,x)]
                if t>1: cl.append(-r[t-1,a])
                elif a not in fixed: cl.append(-a)
                if b not in fixed: cl.append(-b)
                if t<4: cl.append(r[t,b])
                f.append(cl)
    with Solver(name='g4',bootstrap_with=f) as s:
        ans=timed(s,secs,sorted(B-set(fixed)))
        if ans is False: return ans,[-x for x in (s.get_core() or [])]
        if ans is None: return ans,None
        m=set(s.get_model())
        return ans,sorted(V,key=lambda j:sum(lt(i,j) in m for i in V if i!=j))

tasks=[(i,case) for i,t in ts.items() for case in cases(tuple(int(x,16) for x in t))]
print("rooted core cases per template",dict(Counter(i for i,_ in tasks)),flush=True)
start=monotonic()
stats=Counter()
cert=Counter()
for n,(i,(ix,u,v,roots,typ,fixed)) in enumerate(tasks):
    available=259-(monotonic()-start)
    if available<=0: break
    budget=min(7,max(.35,available/(len(tasks)-n)))
    f=formula(ix,roots,typ,fixed)
    deadline=monotonic()+budget
    with Solver(name='g4',bootstrap_with=f) as s:
        cuts=0
        while monotonic()<deadline:
            ans=timed(s,max(.05,deadline-monotonic()))
            if ans is not True:
                label='UNSAT' if ans is False else 'unknown'
                break
            pos=set(s.get_model())
            blue={z for z in range(1,301) if fixed.get(z,z in pos)}
            ans,obj=order_test(blue,fixed,max(.05,deadline-monotonic()))
            if ans is None:
                label='unknown'; break
            if ans is False:
                s.add_clause(obj); cuts+=1; continue
            red={q for q,(a,b) in enumerate(P) if e(obj[a],obj[b]) not in blue}
            ordered={P[q] for q in red}
            k5=sum(all(z in ordered for z in C(T,2)) for T in C(V,5))
            ap=sum(all(z not in ordered for z in ((a,f),(b,f),(b,h),(c,h),(c,d)))
                   for a,b,c,d,h,f in C(V,6))
            deg=[sum(z in p for p in ordered) for z in V]
            assert k5==ap==0 and max(deg)==17 and 210<=len(red)<=212
            print("WITNESS",hex(sum(1<<q for q in red)),len(red),max(deg),k5,ap,flush=True)
            raise SystemExit
        else: label='unknown'
    stats[i,label]+=1
    cert[i]+=cuts
    print(i,ix,(u,v),label,"order-core cuts",cuts,flush=True)
print("coverage",dict(sorted(stats.items())),"cuts",dict(cert),"untried",len(tasks)-sum(stats.values()))
```
