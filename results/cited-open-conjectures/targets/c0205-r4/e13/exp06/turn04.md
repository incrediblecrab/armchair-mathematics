```python
from itertools import combinations, permutations, product
from collections import Counter
import networkx as nx
from pysat.card import CardEnc
from pysat.formula import IDPool
from pysat.solvers import Solver

# Independent enumeration on the nine vertex orbits, not the tree-block cache.
# A heavy quotient cycle lifts to a cycle (also if it meets a fixed point).
# Both signs on a single pair-pair edge would already give a 4-cycle.
# On a quotient forest all signs can be made 0 by flipping vertex pairs;
# the flips at the planted endpoints agree since that edge already has sign 0.
V = range(16)
A, B = set(range(8)), set(range(8,14))
F = {14,15}
fib = [(2*i,2*i+1) for i in range(7)]+[(14,),(15,)]
def mirror(i):
    return i^1 if i<14 else i
plant = {(0,8),(1,9)}
def lift(e):
    u,v=e
    if u<7 and v<7:
        return list(zip(fib[u],fib[v]))
    return list(product(fib[u],fib[v]))

def tree_ok(edges):
    parent=list(V)
    def root(i):
        while parent[i]!=i:
            i=parent[i]
        return i
    degree=[0]*16
    for u,v in edges:
        a,b=root(u),root(v)
        if a==b:
            return False
        parent[a]=b
        degree[u]+=1; degree[v]+=1
    mass=Counter()
    for i in V:
        mass[root(i)]+=1+(degree[i]==1)
    return max(mass.values())<=11

def host(u,v):
    return u!=v and (u not in A or v not in B or (u,v) in plant)
def high_min(i,fixed_inc):
    return 6 if i in F-fixed_inc else 5
def degrees_ok(P,Q,H,ff):
    need=[]; extra=[]
    for part,reverse in ((P,False),(Q,True)):
        lo=ex=0
        for i in part:
            d=high_min(i,ff)
            possible=[j for j in part if not {i,j}<=F and j!=i]
            hi=sum(host(i,j) if reverse else host(j,i) for j in possible)
            hi+=sum((u if reverse else v)==i for u,v in H)
            if hi<d:
                return False
            lo+=max(0,4-sum(host(j,i) if reverse else host(i,j) for j in possible))
            ex+=d-4
        need.append(lo); extra.append(ex)
    return max(4,*need)+max(extra)<=len(H)

# Exact integral packing relaxation. For a nonplanted arc send x=|X|-1
# units from its tail to head, so its tail consumes y=11-x. Lower bounds
# are pre-sent. The two planted cuts give separate head/tail reservations.
def packs(P,Q,H,ff):
    dm=Counter(v for u,v in H); dp=Counter(u for u,v in H)
    cap={i:15-high_min(i,ff) for i in V}
    slack={i:cap[i] for i in P}
    required={i:-cap[i] for i in Q}
    G=nx.DiGraph()
    for u,v in H:
        if (u,v) in plant:
            slack[v]-=7
            required[u]+=5
            continue
        lo=max(1+(dp[u]==1),5 if u in F and v not in F else 1)
        hi=min(10-(dm[v]==1),6 if v in F and u not in F else 10)
        slack[v]-=lo
        required[u]+=11-lo
        G.add_edge(u,v,capacity=hi-lo)
    if min(slack.values())<0:
        return False
    need=sum(max(0,x) for x in required.values())
    if not need:
        return True
    for i,t in required.items():
        G.add_edge(16,i,capacity=max(t,0))
    for j,t in slack.items():
        G.add_edge(j,17,capacity=t)
    return nx.maximum_flow_value(G,16,17)==need

cases=[]
seen=set()
for a,b,f in product(range(4),range(3),range(3)):
    # a1 is Q and b1 is P. The remaining shore pairs and c,d may be renamed.
    pset={4}|set(range(1,1+a))|set(range(5,5+b))|set(range(7,7+f))
    qset=set(range(9))-pset
    P={i for j in pset for i in fib[j]}
    Q=set(V)-P
    if max(len(P),len(Q))>10:
        continue
    groups=[tuple(z for z in G if (z in pset)==t)
            for G in ((1,2,3),(5,6),(7,8)) for t in (False,True)]
    perms=[]
    for pp in product(*(permutations(G) for G in groups)):
        s=list(range(9))
        for G,gg in zip(groups,pp):
            for i,j in zip(G,gg):
                s[i]=j
        perms.append(tuple(s))
    possible=[(i,j) for i in sorted(qset) for j in sorted(pset)
              if not (i<4 and 4<=j<7) and min(i,j)<7]
    fixed=[(i,j) for i in qset for j in pset if min(i,j)>=7]
    for h in range(4+max(len(P),len(Q)),15):
        if h%2 and not fixed:
            continue
        base=[(0,4)]+(fixed if h%2 else [])
        for extra in combinations(possible,h//2-1):
            edges=tuple(sorted(base+list(extra)))
            key=(a,b,f,edges)
            if key in seen:
                continue
            seen.update((a,b,f,tuple(sorted((s[u],s[v]) for u,v in edges))) for s in perms)
            H={e for t in edges for e in lift(t)}
            assert len(H)==h
            if not tree_ok(H):
                continue
            ff={i for u,v in H if {u,v}<=F for i in (u,v)}
            if degrees_ok(P,Q,H,ff) and packs(P,Q,H,ff):
                cases.append((P,Q,H))
print("independent degree + integral packing:",len(cases),
      sorted(Counter((len(P),len(H)) for P,Q,H in cases).items()),flush=True)
assert all(len(H)-max(len(P),len(Q))==4 for P,Q,H in cases)

def bits(s):
    return sum(1<<i for i in s)
def find_bad(E):
    out=[0]*16; inc=[0]*16
    for u,v in E:
        out[u]|=1<<v; inc[v]|=1<<u
    def reach(rows,live):
        seen=todo=live&-live
        while todo:
            b=todo&-todo
            todo^=b
            z=rows[b.bit_length()-1]&live&~seen
            todo|=z; seen|=z
        return seen
    for k in range(4):
        for s in combinations(V,k):
            live=65535^bits(s)
            for reverse,rows in enumerate((out,inc)):
                x=reach(rows,live)
                if x!=live:
                    X,Y=(live^x,x) if reverse else (x,live^x)
                    assert not any(X>>u&1 and Y>>v&1 for u,v in E)
                    return tuple(s),X,Y
    return None

def exact_degrees(P,H,L,O):
    pool=IDPool()
    D={(u,v):pool.id(min((u,v),(mirror(u),mirror(v)))) for u,v in O}
    cnf=[]
    for i in V:
        if i>mirror(i):
            continue
        for side in (0,1):
            low=(i in P)==(side==0)
            forced=sum(e[side]==i for e in H|L)
            row={d for e,d in D.items() if e[side]==i}
            mult=2 if i in F else 1
            lb=((4 if low else 5)-forced+mult-1)//mult
            ub=(4-forced)//mult if low else len(row)
            if lb>ub or lb>len(row) or ub<0:
                return False
            if lb>0:
                cnf+=CardEnc.atleast(list(row),lb,vpool=pool).clauses
            if ub<len(row):
                cnf+=CardEnc.atmost(list(row),ub,vpool=pool).clauses
    with Solver(name="g4",bootstrap_with=cnf) as s:
        return s.solve()

summary=Counter(); layers=Counter(); remaining=[]
for P,Q,H in cases:
    pure=not (A&P and B&Q)
    O={(u,v) for part in (P,Q) for u in part for v in part
       if host(u,v) and not {u,v}<=F}
    # Every invariant four-edge light matching consists of two moving
    # pair-pair orbits. A fixed endpoint in a size-two orbit would repeat.
    # A fixed-fixed light arc would give its fixed tail odd low outdegree.
    lorbits=[{(u,v),(u^1,v^1)} for u in P-F if u%2==0 for v in Q-F if host(u,v)]
    local=Counter()
    for l1,l2 in combinations(lorbits,2):
        L=l1|l2
        if len({u for u,v in L})!=4 or len({v for u,v in L})!=4:
            continue
        local["matchings"]+=1
        # The maximal host is a supergraph of every degree completion.
        # A failed deletion certifies all such subgraphs disconnected.
        bad=find_bad(H|L|O)
        if bad:
            local["disconnected maximal host"]+=1
            layers[pure,len(bad[0])]+=1
        elif not exact_degrees(P,H,L,O):
            local["connected maximal host, infeasible degrees"]+=1
        else:
            local["needs joint witnesses"]+=1
            remaining.append((sorted(P),sorted(H),sorted(L)))
    for k,n in local.items():
        summary[pure,k]+=n
    if pure:
        print("pure forest: P, H, counts =",sorted(P),sorted(H),dict(local),flush=True)
print("totals by planted purity:",sorted(summary.items()))
print("first failing deletion size:",sorted(layers.items()))
print("unresolved forest/matching choices:",len(remaining),remaining[:2])
```
