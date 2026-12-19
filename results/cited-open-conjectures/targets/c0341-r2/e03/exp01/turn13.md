```python
import itertools as it
from collections import Counter, defaultdict, deque
import networkx as nx
from pysat.solvers import Solver

# Finite-state computation for ALL chain lengths. Label square ends (L0,L1)
# and (R0,R1); square edges are K2,2. A join identifies R0 with the next
# L0 and links R1 to the next L1. A cap joins the free opposite pair.
# Equality in the minimum-repair charging bound tiles sites by singletons
# and dimers: a singleton repairs its cap/link; a dimer repairs two opposite
# edges of the square between its sites. Thus consecutive active squares
# are forbidden. Types 1,2 distinguish the two possible repaired matchings.
types = range(3)
pairs = list(it.product(range(5), repeat=2))
def length(y,i,j):
    return 3 if y and (i^j)==y-1 else 1
def caplen(y):
    return 3 if y else 5
def joinlen(y,z):
    return 1 if y or z else 3
def valid(y,z):
    return not (y and z)

# Exact path homomorphism into C5, by available endpoint differences.
steps = {d:{(d-2*j)%5 for j in range(d+1)} for d in (1,3,5)}
def pathok(a,b,d):
    return (b-a)%5 in steps[d]
sq = {y:{(l,r) for l,r in it.product(pairs, repeat=2)
         if all(pathok(l[i],r[j],length(y,i,j)) for i,j in it.product(range(2),repeat=2))}
      for y in types}

# A context is the EXACT relation of endpoint colors from a cap through
# any prefix, including the last join, stopping before a square of type y.
# Transposing the square exchanges its ends without changing its type,
# so these same contexts also describe arbitrary suffixes in reverse.
init = [(y,frozenset(l for l in pairs if pathok(*l,caplen(y)))) for y in types]
seen = set(init)
queue = deque(init)
ntrans = 0
while queue:
    y,A = queue.popleft()
    ends = {r for l,r in sq[y] if l in A}
    for z in types:
        if not valid(y,z):
            continue
        B = frozenset(q for q in pairs if any(q[0]==r[0] and
                      pathok(q[1],r[1],joinlen(y,z)) for r in ends))
        assert B
        ntrans += 1
        if (z,B) not in seen:
            seen.add((z,B))
            queue.append((z,B))
ctx = {y:[A for z,A in seen if z==y] for y in types}
print("reachable prefix states, checked transitions, allowed endpoint differences per square:",
      len(seen),ntrans,{y:sorted(tuple(sorted({(a-b)%5 for a,b in A})) for A in ctx[y])
                        for y in types},flush=True)

# Every C7 is local. A simple cycle using sites on both sides of a
# square must connect the two left terminals outside it (>=3 edges),
# the two right terminals outside it (>=3), and use two square paths
# (>=2 in total). A square alone is even. At a single site its cycles
# run along the cap/link and one two-edge square route on each incident
# side. We explicitly enumerate all the resulting local heptagons.
def addpath(g,u,v,d):
    p = (u,)+tuple(range(len(g),len(g)+d-1))+(v,)
    nx.add_path(g,p)
    return p
def square(g,L,R,y):
    return {(i,j):addpath(g,L[i],R[j],length(y,i,j))
            for i,j in it.product(range(2),repeat=2)}
def via(P,i):
    # R0 -> Li -> R1, including subdivided edges.
    return P[i,0][::-1]+P[i,1][1:]
def localcap(y):
    g=nx.empty_graph(4)
    L,R=(0,1),(2,3)
    p=square(g,L,R,y)
    c=addpath(g,R[1],R[0],caplen(y))
    return g,[(via(p,i)+c[1:-1]) for i in range(2)],(L,)
def localjoin(y,z):
    g=nx.empty_graph(7)
    L,R=(0,1),(2,3)
    S,T=(2,4),(5,6)
    p=square(g,L,R,y)
    q=square(g,T,S,z)
    c=addpath(g,R[1],S[1],joinlen(y,z))
    rims=[]
    for i,j in it.product(range(2),repeat=2):
        rims.append(via(p,i)+c[1:]+via(q,j)[::-1][1:-1])
    return g,rims,(L,T)

def check(g,rims,ends,contexts):
    def X(v,c):
        return 1+5*v+c
    cs=[]
    for v in g:
        cs.append([X(v,c) for c in range(5)])
        cs.extend([-X(v,a),-X(v,b)] for a,b in it.combinations(range(5),2))
    for u,v in g.edges:
        cs.extend([-X(u,a),-X(v,b)] for a,b in pairs if not pathok(a,b,1))
    for (u,v),A in zip(ends,contexts):
        cs.extend([-X(u,a),-X(v,b)] for a,b in pairs if (a,b) not in A)
    cnt=0
    with Solver(name='g4', bootstrap_with=cs) as sol:
        for f in rims:
            assert len(f)==len(set(f))==7 and all(g.has_edge(v,f[i-1]) for i,v in enumerate(f))
            for defect in range(7):
                word=[0]
                for i in range(7):
                    word.append((word[-1]+(1 if i!=defect else -1))%5)
                assert word[-1]==0
                pins=[X(v,c) for v,c in zip(f,word)]
                if not sol.solve(assumptions=pins):
                    return cnt,(f,defect,contexts)
                model=set(sol.get_model())
                col=[next(j for j in range(5) if X(v,j) in model) for v in range(len(g))]
                assert tuple(col[v] for v in f)==tuple(word[:-1])
                assert all(pathok(col[u],col[v],1) for u,v in g.edges)
                assert all((col[u],col[v]) in A for (u,v),A in zip(ends,contexts))
                cnt+=1
    return cnt,None

stats=Counter()
for y in types:
    g,rims,ends=localcap(y)
    for A in ctx[y]:
        n,bad=check(g,rims,ends,(A,))
        assert not bad,(y,bad)
        stats["cap context configurations"]+=1
        stats["cap precolorings extended"]+=n
    for z in types:
        if not valid(y,z):
            continue
        g,rims,ends=localjoin(y,z)
        for A,B in it.product(ctx[y],ctx[z]):
            n,bad=check(g,rims,ends,(A,B))
            assert not bad,(y,z,bad)
            stats["join context configurations"]+=1
            stats["join precolorings extended"]+=n
print("exact all-length C5 precolor extension checks:",dict(stats),flush=True)

# Independent cross-check of the tiling description, including all cap edge
# choices and orientations of repaired square matchings before isomorphism.
for t in range(1,9):
    total=0
    for ys in it.product(types,repeat=t):
        if all(valid(y,z) for y,z in zip(ys,ys[1:])):
            total+=(1 if ys[0] else 3)*(1 if ys[-1] else 3)
    print("t, labeled minimum-repair tilings:",t,total)
```
