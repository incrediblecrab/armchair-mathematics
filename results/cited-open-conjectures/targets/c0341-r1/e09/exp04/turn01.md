```python
from itertools import combinations
from fractions import Fraction as F
from collections import Counter
import random, time
import networkx as nx
import numpy as np
from scipy.optimize import linprog
from pysat.solvers import Solver

rng = random.Random(261030719)
start = time.monotonic()
def edge(u, v):
    return tuple(sorted((u, v)))

# Ring 0,...,5; poles 6,7. Midpoint 8+i bisects core edge i in lexicographic order.
core = sorted({edge(i, (i+1)%6) for i in range(6)} |
              {edge(i, p) for i in range(6) for p in (6,7)})
mid = {e:8+i for i,e in enumerate(core)}
E = {edge(v,mid[e]) for e in core for v in e}
for p in (6,7):
    for i in range(6):
        face = (p,i,(i+1)%6)
        E.update(combinations(sorted(mid[edge(a,b)] for a,b in combinations(face,2)),2))
E = sorted(E)
idx = {e:i for i,e in enumerate(E)}
ALL = (1<<len(E))-1
G = nx.Graph()
G.add_nodes_from(range(26))
G.add_edges_from(E)
assert len(E)==72 and nx.check_planarity(G)[0]

cycles = []
def dfs(v, path, mask):
    if len(path) in (3,5) and path[1]<v and G.has_edge(v,path[0]):
        cycles.append(mask | 1<<idx[edge(v,path[0])])
    if len(path)<5:
        for w in G[v]:
            if w>path[0] and w not in path:
                dfs(w,path+[w],mask | 1<<idx[edge(v,w)])
for v in G:
    dfs(v,[v],0)
assert len(cycles)==len(set(cycles))
def bits(m):
    while m:
        b=m&-m
        yield b.bit_length()-1
        m-=b

def perm(d,s,flip):
    q=[(d+s*i)%6 for i in range(6)]+[6+flip,7-flip]
    q+= [mid[edge(q[a],q[b])] for a,b in core]
    return [idx[edge(q[a],q[b])] for a,b in E]
sym = [perm(d,s,f) for d in range(6) for s in (-1,1) for f in (0,1)]
def canonical(m):
    B=list(bits(m))
    return min(sum(1<<p[i] for i in B) for p in sym)

def unit(m):
    U=nx.Graph()
    U.add_nodes_from(range(26))
    U.add_edges_from(E[i] for i in bits(m))
    return U

def base_lp(cliques):
    A=np.array([[int(v in I) for I in cliques] for v in range(26)],dtype=float)
    r=linprog(np.ones(len(cliques)),A_ub=-A,b_ub=-np.ones(26),method="highs")
    assert r.success
    q=lambda x:F(float(x)).limit_denominator(10**6)
    x=list(map(q,r.x))
    w=list(map(q,-r.ineqlin.marginals))
    assert min(x)>=0 and min(w)>=0 and sum(w)==sum(x)
    assert all(sum(x[i] for i,I in enumerate(cliques) if v in I)>=1 for v in range(26))
    assert all(sum(w[v] for v in I)<=1 for I in cliques)
    return sum(w)

def safe_color(m):
    U=unit(m)
    safe=[(a,b) for i,(a,b) in enumerate(E) if not (m>>i)&1
          and not (U[a].keys() & U[b].keys())]
    X=lambda v,c:5*v+c+1
    with Solver(name='g3') as S:
        for v in U:
            for c in range(5):
                S.add_clause([X(v,j) for j in range(5) if j!=c])
            for t in combinations(range(5),3):
                S.add_clause([-X(v,c) for c in t])
        for a,b in U.edges():
            for c in range(5):
                S.add_clause([-X(a,c),-X(b,c)])
        for a,b in safe:
            for i,j in combinations(range(5),2):
                S.add_clause([-X(a,i),-X(a,j),-X(b,i),-X(b,j)])
        S.add_clause([X(0,0)])
        S.add_clause([X(0,1)])
        if not S.solve():
            return len(safe),False
        pos=set(S.get_model())
        C=[sum(1<<c for c in range(5) if X(v,c) in pos) for v in U]
        assert all(t.bit_count()==2 for t in C)
        assert all(not C[a]&C[b] for a,b in U.edges())
        assert all((C[a]&C[b]).bit_count()<=1 for a,b in safe)
        return len(safe),True

print("host edges",len(E),"forbidden cycles",dict(Counter(c.bit_count() for c in cycles)),flush=True)
seeds={}
def search(name,p,seconds,quota):
    deadline=time.monotonic()+seconds
    left=set(range(72)); O=[]
    while left:
        i=min(left); orb=[]
        while i in left:
            left.remove(i); orb.append(i); i=p[i]
        O.append(sum(1<<i for i in orb))
    g={i:j for j,o in enumerate(O) for i in bits(o)}
    forbidden={sum(1<<j for j in {g[i] for i in bits(c)}) for c in cycles}
    by=[[] for _ in O]
    for c in forbidden:
        for j in bits(c): by[j].append(c)
    n=len(O); full=(1<<n)-1; found=tries=0; reason='time'
    with Solver(name='g3',bootstrap_with=[[-j-1 for j in bits(c)] for c in forbidden]) as S:
        while time.monotonic()<deadline and found<quota:
            S.conf_budget(20000)
            sat=S.solve_limited()
            if sat is None: continue
            if not sat:
                reason='exhausted'; break
            tries+=1
            q=sum(1<<(j-1) for j in S.get_model() if 1<=j<=n)
            order=list(bits(full^q)); rng.shuffle(order)
            for j in order:
                t=q|1<<j
                if all(t&c!=c for c in by[j]): q=t
            m=sum(O[j] for j in bits(q))
            U=unit(m)
            cliques=list(nx.find_cliques(nx.complement(U)))
            bad=[I for I in cliques if len(I)>=12]
            if bad:
                rng.shuffle(bad)
                ws=set()
                for I in bad[:60]:
                    for _ in range(1 if len(I)==12 else 5):
                        T=I if len(I)==12 else rng.sample(I,12)
                        ws.add(tuple(sorted({g[idx[e]] for a,b in combinations(T,2)
                                             if (e:=edge(a,b)) in idx})))
                for W in ws:
                    S.add_clause([j+1 for j in W])
            else:
                S.add_clause([j+1 for j in bits(full^q)])
                cm=canonical(m)
                if cm in seeds: continue
                assert max(map(len,cliques))==11
                assert all(cm&c!=c for c in cycles)
                chi=base_lp(cliques)
                ns,ok=safe_color(cm)
                seeds[cm]=(chi,ns,ok)
                found+=1
                print("seed",name,f"{cm:018x}","unit",cm.bit_count(),"alpha",11,
                      "exact_base",str(chi),"safe3",ns,"safe_(5:2)",ok,flush=True)
        if found==quota: reason='quota'
    print("search",name,"orbits",n,"trials",tries,"new",found,reason,flush=True)

for name,p,sec,quota in [
    ('rot1',perm(1,1,0),12,8),('rot2',perm(2,1,0),22,10),
    ('rot3',perm(3,1,0),24,10),('screw',perm(1,1,1),12,6),
    ('mirror',perm(0,-1,0),25,6),('swap',perm(0,1,1),25,6),
    ('free',perm(0,1,0),60,10)]:
    search(name,p,sec,quota)
print("distinct",len(seeds),"base histogram",dict(Counter(str(t[0]) for t in seeds.values())),
      "elapsed",round(time.monotonic()-start,1),flush=True)
```
