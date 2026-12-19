```python
from itertools import combinations, product
from collections import Counter, defaultdict
from functools import lru_cache
from threading import Timer
from time import monotonic
import networkx as nx
from pysat.card import CardEnc
from pysat.formula import IDPool
from pysat.solvers import Solver

G = nx.from_graph6_bytes(b"KHaKAD@CH_`o")
E = sorted(tuple(sorted(e)) for e in G.edges())
V = tuple(range(18))
F = (1 << 18) - 1
def mask(it): return sum(1 << x for x in it)
def bits(m):
    while m:
        t = m & -m
        yield t.bit_length()-1
        m ^= t
def var(i,j): return 1+18*i+j
L = [mask(j for j in V if i!=j and not set(E[i]).isdisjoint(E[j])) for i in V]
autos = [tuple(E.index(tuple(sorted((a[x],a[y])))) for x,y in E)
         for a in nx.algorithms.isomorphism.GraphMatcher(G,G).isomorphisms_iter()]
pairs = set(combinations(V,2))
reps = []
while pairs:
    p,q = (9,16) if (9,16) in pairs else min(pairs)
    orb = {tuple(sorted((a[p],a[q]))) for a in autos}
    reps.append((p,q,len(orb)))
    pairs -= orb
assert len(reps)==49 and sum(w for _,_,w in reps)==153

def unions(parts):
    a = [0]
    for t in parts: a += [x|t for x in a]
    return a

def shores(B,alive,bridges):
    disc,low = {},{}
    parts = []
    splits = []
    def visit(i,parent):
        low[i]=disc[i]=len(disc)
        sub=1<<i
        for j in bits(B[i]&alive):
            if j not in disc:
                child=visit(j,i)
                sub |= child
                low[i]=min(low[i],low[j])
                if bridges and low[j]>disc[i]: splits.append((i,j,child))
            elif j!=parent:
                low[i]=min(low[i],disc[j])
        return sub
    for i in bits(alive):
        if i not in disc: parts.append(visit(i,-1))
    for u in unions(parts)[1:-1]:
        yield u,alive^u,0
    for i,j,child in splits:
        part=next(t for t in parts if t>>i & 1)
        for ext in unions([t for t in parts if t!=part]):
            w=child|ext
            yield alive^w,w,var(i,j)
            yield w,alive^w,var(j,i)

def inspect_sample(p,q,C,rows,zero):
    D=nx.DiGraph()
    D.add_nodes_from(V)
    D.add_edges_from((i,j) for i in V for j in bits(rows[i]))
    assert all(sorted((D.in_degree(i),D.out_degree(i)))==[4,5] for i in V)
    H=D.subgraph(bits(C)).copy()
    bypass=[]
    hist=Counter()
    for i,j in list(H.edges()):
        H.remove_edge(i,j)
        b=nx.algorithms.connectivity.local_node_connectivity(H,i,j)
        H.add_edge(i,j)
        r=sum(D.has_edge(i,z) and D.has_edge(z,j) for z in (p,q))
        hist[b,r]+=1
        assert b+r<4
        if b>=2: bypass.append((1<<i,1<<j,4-b))
    checked=0
    for d in range(4):
        for S in combinations(V,d):
            live=F^mask(S)
            dag=nx.condensation(H.subgraph(bits(live)))
            ix=dict(dag.graph["mapping"])
            for z in (p,q):
                if live>>z & 1:
                    ix[z]=18+z
                    dag.add_node(ix[z])
            for i,j in D.edges():
                if i in ix and j in ix and (i in (p,q) or j in (p,q)):
                    dag.add_edge(ix[i],ix[j])
            assert nx.is_strongly_connected(dag)
            checked+=1
    assert checked==988
    removable=[]
    for i,j in list(D.edges()):
        if D.out_degree(i)==4 or D.in_degree(j)==4: continue
        D.remove_edge(i,j)
        if nx.algorithms.connectivity.local_node_connectivity(D,i,j)>=4:
            removable.append((i,j))
        D.add_edge(i,j)
    print("first strong bypass-pass rows",rows,"988 deletions; core (b,r)",sorted(hist.items()),
          "removable fixed / all",sum(bool(L[i]>>j & 1 and C>>i & C>>j & 1)
                                       for i,j in removable),len(removable),flush=True)

    # Count every labeled port rebuild of this very same oriented core,
    # including both possible port types rather than fixing the reversal.
    needed=[(u,w) for u,w in zero if not any(rows[i]&C&w for i in bits(u&C))]
    target=(1<<len(needed))-1
    cover={(i,j):mask(k for k,(u,w) in enumerate(needed) if u>>i & w>>j & 1)
           for i in V for j in V if i!=j and (i in (p,q) or j in (p,q))}
    @lru_cache(None)
    def cov(z,out,a):
        t=0
        for i in bits(a): t |= cover[z,i] if out else cover[i,z]
        return t
    groups=[]
    for i in bits(C):
        opts=[]
        for a,b,c,d in product(range(2),repeat=4):
            if sorted((H.out_degree(i)+a+c,H.in_degree(i)+b+d))==[4,5]:
                opts.append(tuple(x<<i for x in (a,b,c,d)))
        groups.append(opts)
    deg=bp=strong=0
    for pattern in product(*[t for t in groups if len(t)>1]):
        ip,op,iq,oq=(sum(t[k] for t in pattern)+sum(t[0][k] for t in groups if len(t)==1)
                      for k in range(4))
        for pq,qp in ((0,0),(0,1),(1,0),(1,1)):
            if (sorted((ip.bit_count()+qp,op.bit_count()+pq))!=[4,5] or
                sorted((iq.bit_count()+pq,oq.bit_count()+qp))!=[4,5]): continue
            deg+=1
            if any(int(bool(ip&x and op&y))+int(bool(iq&x and oq&y))>=t
                   for x,y,t in bypass): continue
            bp+=1
            z=cov(p,False,ip)|cov(p,True,op)|cov(q,False,iq)|cov(q,True,oq)
            if pq: z |= cover[p,q]
            if qp: z |= cover[q,p]
            strong+=int(z==target)
    assert strong
    print("all labeled rebuilds of this oriented core: degree / bypass / also strong",
          deg,bp,strong,flush=True)

def test(p,q,seconds,audit):
    C=F^(1<<p)^(1<<q)
    K=tuple(bits(C))
    B=[L[i]&C if C>>i & 1 else 0 for i in V]
    pool=IDPool(start_from=325)
    with Solver(name='g4') as s:
        def equal(xs,n):
            for cl in CardEnc.equals(lits=xs,bound=n,vpool=pool).clauses: s.add_clause(cl)
        def OR(xs):
            a=pool.id()
            s.add_clause([-a]+xs)
            for x in xs: s.add_clause([a,-x])
            return a
        inc=[[] for i in V]
        for i,j in combinations(V,2):
            if L[i]>>j & 1:
                if B[i]>>j & 1:
                    s.add_clause([var(i,j)])
                    s.add_clause([var(j,i)])
            else:
                xs=[var(i,j),var(j,i)] if C>>i & C>>j & 1 else [pool.id()]
                inc[i]+=xs
                inc[j]+=xs
        for xs in inc: equal(xs,1)
        hi=[pool.id() for i in V]
        s.add_clause([hi[p]])
        equal(hi,9)
        for i in V:
            if C>>i & 1:
                other=tuple(bits(C & ~B[i] & ~(1<<i)))
                out=[OR([var(i,j) for j in other]),var(i,p),var(i,q)]
                inn=[OR([var(j,i) for j in other]),var(p,i),var(q,i)]
            else:
                out=[var(i,j) for j in V if j!=i]
                inn=[var(j,i) for j in V if j!=i]
            equal(out+[-hi[i]],5-B[i].bit_count())
            equal(inn+[hi[i]],5-B[i].bit_count())

        def cross(u,w):
            return tuple(var(i,j) for i in bits(u) for j in bits(w & ~B[i]))
        zero=[]
        for S in combinations(V,3):
            for u,w,_ in shores(B,F^mask(S),False):
                if min(u.bit_count(),w.bit_count())<2: continue
                zero.append((u,w))
                s.add_clause(list(cross(u,w)))

        for m in range(3):
            dom=defaultdict(list)
            made=set()
            for S in combinations(K,3-m):
                for u,w,e in shores(B,C^mask(S),True):
                    xs=cross(u,w)
                    if (e,xs) in made or (not e and not xs): continue
                    made.add((e,xs))
                    a=pool.id()
                    if e:
                        for x in xs: s.add_clause([-a,-x])
                        dom[e].append(a)
                    else:
                        if len(xs)>1:
                            for cl in CardEnc.atmost(lits=list(xs),bound=1,vpool=pool).clauses:
                                s.add_clause([-a]+cl)
                        for x in xs: dom[x].append(a)
            for i in K:
                for j in K:
                    if i==j: continue
                    e=var(i,j)
                    for zs in combinations((p,q),m):
                        cond=[-x for z in zs for x in (var(i,z),var(z,j))]
                        s.add_clause([-e,-hi[i],hi[j]]+cond+dom[e])
        timer=Timer(seconds,s.interrupt)
        timer.start()
        try: ans=s.solve_limited(expect_interrupt=True)
        finally:
            timer.cancel()
            timer.join()
            s.clear_interrupt()
        if ans and audit:
            model={x for x in s.get_model() if x>0}
            rows=[mask(j for j in V if i!=j and var(i,j) in model) for i in V]
            inspect_sample(p,q,C,rows,zero)
        return ans

start=monotonic()
counts=Counter()
for i,(p,q,w) in enumerate(reps):
    if monotonic()-start>258: break
    ans=test(p,q,20 if i==0 else 3.5,not counts['True'])
    counts[str(ans)]+=w
    print((p,q),"strong plus b+r screen, no full criticality constraint",ans,
          "multiplicity",w,flush=True)
print("labeled pairs by status",dict(counts),"untested",153-sum(counts.values()),
      "elapsed",round(monotonic()-start,1))
```
