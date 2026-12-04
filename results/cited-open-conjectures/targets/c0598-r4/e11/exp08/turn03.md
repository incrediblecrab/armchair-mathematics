```python
from itertools import combinations
from collections import Counter
from time import monotonic
from random import Random
import networkx as nx
from networkx.algorithms.isomorphism import GraphMatcher
from pysat.solvers import Solver

V = range(50)
F = (1<<50)-1
rng = Random(731)
def bits(m):
    while m:
        z = m & -m
        yield z.bit_length()-1
        m ^= z
def tr(v,a,b):
    return 25*(v//25)+5*((v//5+a)%5)+(v+b)%5
H = [0]*50
def add(u,v):
    H[u] |= 1<<v
    H[v] |= 1<<u
for x in range(5):
    for y in range(5):
        u=5*x+y
        add(u,tr(u,0,1))
        add(u+25,tr(u+25,0,2))
        for t in range(5):
            add(u,25+5*t+(y+(t-x)**2)%5)
ns=[list(bits(m)) for m in H]
mid=[[-1]*50 for _ in V]
for u,v in combinations(V,2):
    if not H[u]>>v&1:
        (c,)=bits(H[u]&H[v])
        mid[u][v]=mid[v][u]=c
def perm(root,images):
    source=[0]+ns[0]
    target=[root]+images
    def rooted(seq):
        g=nx.Graph()
        for i,v in enumerate(seq):
            g.add_node(v,k=i)
        for v in V:
            if v not in g:
                g.add_node(v,k=-1)
        for u in V:
            for v in ns[u]:
                g.add_edge(u,v)
        return g
    gm=GraphMatcher(rooted(source),rooted(target),node_match=lambda x,y:x['k']==y['k'])
    f=next(gm.isomorphisms_iter())
    p=tuple(f[v] for v in V)
    assert all({p[u] for u in ns[v]}==set(ns[p[v]]) for v in V)
    return p
n=ns[0]
gen=[perm(0,n[1:]+n[:1]),perm(0,[n[1],n[0]]+n[2:]),perm(25,ns[25])]
gen += [tuple(tr(v,1,0) for v in V),tuple(tr(v,0,1) for v in V)]
# Verified generators make every root equivalent and realize S_7 at root 0.
maps=[tuple(V)]
for i in range(191):
    p=maps[-1]
    for j in range(9):
        q=rng.choice(gen)
        p=tuple(q[v] for v in p)
    maps.append(p)
assert all(all({p[u] for u in ns[v]}==set(ns[p[v]]) for v in V) for p in maps)
print("symmetries verified",len(set(maps)),flush=True)

def graph(mask):
    g=H.copy()
    for c in bits(mask):
        for v in ns[c]:
            g[v] |= H[c] ^ (1<<v)
    return g

# A previously unchorded path might acquire an edge. A path discovered later
# might use that edge: keep both positive and negative midpoint literals.
def paths(g,start,limit):
    def dfs(v,allow,p):
        if len(p)==7:
            yield p
        else:
            nxt=allow & ~(g[v]|1<<v)
            for w in bits(g[v]&allow):
                yield from dfs(w,nxt,p+(w,))
    seen=set()
    for p in dfs(start,F,(start,)):
        c=set()
        for i,j in combinations(range(7),2):
            u,v=p[i],p[j]
            m=mid[u][v]
            assert bool(g[u]>>v&1)==(j==i+1)
            if m>=0:
                c.add(-(m+1) if j==i+1 else m+1)
        c=tuple(sorted(c))
        if c not in seen:
            seen.add(c)
            yield c
            if len(seen)>=limit:
                return

def dom(g):
    cl=[g[v]|1<<v for v in V]
    for d in combinations(V,4):
        a,b,c,e=d
        if cl[a]|cl[b]|cl[c]|cl[e]==F:
            return d

# With >=4 selected original neighbors of v, v and its <=3 remaining
# original neighbors dominate G (unique midpoint for every H-nonedge).
cores=[]
deadline=monotonic()+210
for k in (0,1,2,3):
    s=Solver(name="cadical195")
    for v in V:
        for a in combinations(ns[v],k+1):
            s.add_clause([-(u+1) for u in a])
    for i,u in enumerate(ns[0]):
        s.add_clause([u+1 if i<k else -(u+1)])
    for c in cores:
        s.add_clause(c)
    steps=tries=0
    start=monotonic()
    status="open"
    while monotonic()<deadline:
        s.conf_budget(18000)
        ans=s.solve_limited()
        tries+=1
        if ans is None:
            continue
        if not ans:
            status="UNSAT"
            break
        model=s.get_model()
        mask=sum(1<<v for v in V if model[v]>0)
        assert max((h&mask).bit_count() for h in H)==k
        g=graph(mask)
        clauses=[]
        starts=list(V)
        rng.shuffle(starts)
        for v in starts:
            clauses.extend(paths(g,v,2))
            if len(clauses)>=16:
                break
        if not clauses:
            d=dom(g)
            print("PATH-FREE",k,hex(mask),"initial W4 empty-row certificate",d,flush=True)
            if d is None:
                status="needs unrestricted W4"
                break
            # This quadruple continues to dominate when these centers remain selected.
            core=mask
            for u in list(bits(core)):
                trial=core ^ (1<<u)
                gt=graph(trial)
                if F==sum(1<<w for w in V if w in d or any(gt[t]>>w&1 for t in d)):
                    core=trial
            clauses=[tuple(-v-1 for v in bits(core))]
        steps+=1
        fresh=set()
        for c in set(clauses):
            for p in maps[:48]:
                fresh.add(tuple(sorted((1+p[l-1]) if l>0 else -(1+p[-l-1]) for l in c)))
        for c in fresh:
            s.add_clause(c)
        # Reuse a bounded pool of globally valid clauses across symmetry branches.
        if len(cores)<100000:
            cores.extend(sorted(fresh)[:100000-len(cores)])
        if steps in (10,100,500):
            print("progress",k,steps,"centers",mask.bit_count(),"learned family clauses",s.nof_clauses(),flush=True)
    print("max selected neighbors",k,status,"models",steps,"SAT calls",tries,"seconds",round(monotonic()-start,2),flush=True)
    s.delete()
    if status!="UNSAT":
        break
```
