```python
from itertools import combinations
from functools import lru_cache
from collections import Counter
from time import monotonic
from random import Random
import networkx as nx

rng = Random(749303)
def edge(u,v): return tuple(sorted((u,v)))
H = nx.Graph()
H.add_nodes_from(range(38))
def X(i): return (9+i%9,i%9,18+i%9)
for i in range(9):
    t,a,d=X(i); T,A,D=X(i+1); r=27+i
    H.add_edges_from([(36,t),(37,d),(a,t),(a,d),(t,T),(d,D)])
    H.add_edges_from((r,x) for x in (t,a,d,T,A,D))
edges=sorted(edge(u,v) for u,v in H.edges())
idx={e:i for i,e in enumerate(edges)}
def bit(u,v): return 1<<idx[edge(u,v)]
assert len(edges)==108 and nx.check_planarity(H)[0]
ALL=(1<<108)-1
V=(1<<38)-1
def ids(m):
    while m:
        b=m&-m; yield b.bit_length()-1; m-=b

cy={3:[],5:[],7:[]}
def visit(root,u,seen,n,first,mask):
    if n in cy and first<u and H.has_edge(u,root):
        cy[n].append(mask|bit(root,u))
    if n<7:
        for v in H[u]:
            if v>root and not (seen>>v)&1:
                visit(root,v,seen|1<<v,n+1,v if n==1 else first,mask|bit(u,v))
for v in H: visit(v,v,1<<v,1,-1,0)
assert [len(z) for z in cy.values()]==[72,252,2088]

reps=[(36,9),(0,9),(0,27),(9,10),(9,27)]
syms=[]
for shift in range(9):
    for sign in (-1,1):
        for swap in (0,1):
            def perm(v):
                if v>=36: return (v^swap)
                j,i=divmod(v,9)
                if swap and j in (1,2): j=3-j
                return 9*j+(shift+sign*i-(j==3 and sign==-1))%9
            p=[idx[edge(perm(u),perm(v))] for u,v in edges]
            assert len(set(p))==108
            syms.append(p)

# For each marked edge, exhaustively classify all possible 7-cycle witnesses.
# Sampling will enforce one such cycle, rather than spending trials on bipartite masks.
witnesses=[]
for rep in reps:
    ei=idx[edge(*rep)]
    stabilizer=[p for p in syms if p[ei]==ei]
    universe={c for c in cy[7] if (c>>ei)&1}
    seeds=[]
    while universe:
        c=min(universe)
        orbit={sum(1<<p[j] for j in ids(c)) for p in stabilizer}
        assert orbit<=universe
        seeds.append(c); universe-=orbit
    witnesses.append(seeds)
print("7-cycle/marked-edge orbit counts:",list(map(len,witnesses)),flush=True)

# Forbid exactly the cycles in the specification. A legal selection can be
# extended greedily without invalidating the planted witness or the marked edge.
conf=[]
for rep in reps:
    eb=bit(*rep)
    bad=cy[3]+cy[5]+[c for c in cy[7] if not c&eb]
    D=[[] for _ in edges]
    for c in bad:
        for j in ids(c): D[j].append(c^(1<<j))
    for row in D: row.sort(key=int.bit_count)
    conf.append(D)
def complete(mask,j):
    order=list(ids(ALL^mask)); rng.shuffle(order)
    for k in order:
        if not any((c&mask)==c for c in conf[j][k]):
            mask |= 1<<k
    return mask

def adjacency(mask):
    N=[0]*38
    for j in ids(mask):
        u,v=edges[j]; N[u]|=1<<v; N[v]|=1<<u
    return N
def independent(mask):
    N=adjacency(mask)
    @lru_cache(None)
    def opt(S):
        if not S: return 0
        # A leaf can always be used in some maximum independent set.
        best=-1; chosen=None
        for u in ids(S):
            deg=(N[u]&S).bit_count()
            if deg<=1:
                return (1<<u)|opt(S&~(N[u]|(1<<u)))
            if deg>best: best,chosen=deg,u
        b=1<<chosen
        x=opt(S^b)
        y=b|opt(S&~(N[chosen]|b))
        return x if x.bit_count()>y.bit_count() else y
    I=opt(V)
    opt.cache_clear()
    return I

def audit(j,m):
    E=bit(*reps[j])
    assert m&E and all((c&m)!=c for c in cy[3]+cy[5])
    sevens=[c for c in cy[7] if (c&m)==c]
    assert sevens and all(c&E for c in sevens)
    g=nx.Graph(); g.add_nodes_from(range(38))
    g.add_edges_from(edges[z] for z in ids(m))
    a=max(map(len,nx.find_cliques(nx.complement(g))))
    u,v=reps[j]; g.remove_edge(u,v); g.add_edges_from([(u,38),(38,39),(39,v)])
    b=max(map(len,nx.find_cliques(nx.complement(g))))
    assert nx.check_planarity(g)[0] and b==a+1
    print("verified orbit,mask,edges,#7,alphaF,alphaG,oddgirthG:",
          j,hex(m),m.bit_count(),len(sevens),a,b,9,flush=True)
    return a

start=monotonic()
best=[39]*5
bm=[None]*5
hist=[Counter() for _ in reps]
tasks=[(j,c) for j,cs in enumerate(witnesses) for c in cs]
# Each fixed witness gets its own search population. Equal-score moves
# permit transitions between distinct maximal admissible edge selections.
pop={}
rounds=0
while monotonic()-start<245 and min(best)>16:
    rng.shuffle(tasks)
    for j,c in tasks:
        if monotonic()-start>=245 or min(best)<=16: break
        key=(j,c)
        if key not in pop or rng.random()<0.12:
            base=c
        else:
            oldscore,base=pop[key]
            removable=list(ids(base^c))
            for z in rng.sample(removable,min(len(removable),rng.choice((3,5,8,12,16,24)))):
                base^=1<<z
        m=complete(base,j)
        I=independent(m); a=I.bit_count(); hist[j][a]+=1
        if key not in pop or a<=pop[key][0] or rng.random()<0.025:
            pop[key]=(a,m)
        if a<best[j]:
            best[j]=a; bm[j]=m
            if a<=17: assert audit(j,m)==a
    rounds+=1
print("rounds",rounds,"histograms of exact alpha:",[dict(sorted(x.items())) for x in hist])
print("best masks by orbit",[(a,hex(m) if m is not None else None) for a,m in zip(best,bm)])
for j,m in enumerate(bm):
    if m is not None: audit(j,m)
```
