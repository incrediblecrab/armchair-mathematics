```python
from itertools import combinations
from functools import lru_cache
from collections import Counter
from math import comb
from time import monotonic
from pysat.solvers import Solver
from pysat.card import CardEnc, EncType

start = monotonic()
reps = [int(s,16) for s in (
    "3488204575f0f81f0","3488206535f0f81f0","3488207515f0f81f0",
    "3488303595f0f80f0","3488303d85f0f80f0","3488303c79f0f830c",
    "3488303c78f0f830c","3488189d38f0f818c","34883e6104f279268")]
pairs = list(combinations(range(12),2))
ALL = (1<<12)-1

# Test *every* layout of two disjoint red-triangle-free 12-sets,
# not just consecutive or interleaved copies. Let x be the singleton.
# H and J are the red graphs induced on the two blocks. Delete the
# blue neighbors of x from each to get red graphs A and B. For each
# red edge uv in A, the union of the cross-blue neighborhoods of u,v
# must cover every edge of B: otherwise x extends a red K4 to a K5.
# Thus q_u+q_v >= tau(B), where q counts incident cross-blue edges.
def bits(s):
    while s:
        b = s & -s
        yield b.bit_length()-1
        s ^= b

def block(m):
    adj = [0]*12
    for t,(a,b) in enumerate(pairs):
        if m>>t&1:
            adj[a] |= 1<<b
            adj[b] |= 1<<a
    @lru_cache(None)
    def alpha(S):
        if not S: return 0
        v = (S & -S).bit_length()-1
        T = S ^ (1<<v)
        return max(alpha(T),1+alpha(T & ~adj[v]))
    def double_matching(S):
        # Maximum matching in the bipartite double cover, so M/2 is
        # a fractional red matching on S. Summing q_u+q_v >= tau(B)
        # against it gives an integer lower bound on total cross edges.
        mate = [-1]*12
        def augment(v,seen):
            for w in bits(adj[v]&S):
                if w in seen: continue
                seen.add(w)
                if mate[w]<0 or augment(mate[w],seen):
                    mate[w]=v
                    return True
            return False
        return sum(augment(v,set()) for v in bits(S))
    eb = 66-m.bit_count()
    assert alpha(ALL)<=5 and all(not (adj[i]&adj[j]) for i,j in pairs if adj[i]>>j&1)
    types = {}
    for X in range(1<<12):
        d = X.bit_count()
        # The AP-free 13-set comprising this block and x has <=42 blue edges.
        if d>42-eb or alpha(X)>=5: continue
        S = ALL^X
        tau = S.bit_count()-alpha(S)
        M = double_matching(S)
        types.setdefault((d,tau,M),[]).append(X)
    return adj,eb,types

blocks = [block(m) for m in reps]
def lower(A,B):
    da,ta,ma = A
    db,tb,mb = B
    return da+db+max((ma*tb+1)//2,(mb*ta+1)//2)

remaining = []
hist = Counter()
for i,(_,ea,ts) in enumerate(blocks):
    for j in range(i,len(blocks)):
        _,eb,us = blocks[j]
        attainable = []
        for t,xx in ts.items():
            for u,yy in us.items():
                if t[0]+u[0]<6: continue
                val = ea+eb+lower(t,u)
                attainable.append(val)
                if val<=90:
                    remaining.append((i,j,t,u,xx,yy))
        hist[min(attainable)]+=1
print("minimum required total blue edges by unordered block-type pair:",dict(sorted(hist.items())),
      "global AP-free cap 90; remaining signature pairs",len(remaining),
      "remaining labeled neighborhood choices",sum(len(x)*len(y) for *_,x,y in remaining),
      flush=True)

# For any surviving (A,B), the *only* obstruction across the two
# blocks is a red K5 through x. Compute the corresponding minimum
# cross-edge cover exactly up to the available budget. Cross edges
# outside A x B can be omitted for this necessary-condition test.
import networkx as nx
def graph_of(i,X):
    vs = list(bits(ALL^X))
    G = nx.Graph()
    G.add_nodes_from(range(len(vs)))
    G.add_edges_from((a,b) for a,b in combinations(range(len(vs)),2)
                     if blocks[i][0][vs[a]]>>vs[b]&1)
    return G
def iso_classes(i,xs):
    classes = {}
    for x in xs:
        g = graph_of(i,x)
        key = tuple(sorted(d for _,d in g.degree()))
        group = classes.setdefault(key,[])
        if not any(nx.is_isomorphic(g,h) for h in group):
            group.append(g)
    return [g for group in classes.values() for g in group]
def cover(A,B,cap):
    a,b = len(A),len(B)
    x = lambda i,j: 1+i*b+j
    C = [[x(i,k),x(i,l),x(j,k),x(j,l)] for i,j in A.edges() for k,l in B.edges()]
    enc = CardEnc.atmost(list(range(1,a*b+1)),bound=cap,top_id=a*b,encoding=EncType.seqcounter)
    C.extend(enc.clauses)
    with Solver(name="g4",bootstrap_with=C,with_proof=True) as s:
        s.conf_budget(35000)
        ans = s.solve_limited()
        if ans is not False: return str(ans)
        with Solver(name="m22",bootstrap_with=C) as ch:
            for line in s.get_proof():
                if line.startswith("d"): continue
                cl = list(map(int,line.split()))
                assert cl.pop()==0
                ok,_ = ch.propagate(assumptions=[-v for v in cl])
                if ok: return "unchecked"
                if not cl: return "checked UNSAT"
                ch.add_clause(cl)
        return "unchecked"
out = Counter()
memo = {}
for i,j,t,u,xx,yy in remaining:
    if monotonic()>start+90: break
    for k,s,xs in ((i,t,xx),(j,u,yy)):
        if (k,s) not in memo: memo[k,s] = iso_classes(k,xs)
    for a in memo[i,t]:
        for b in memo[j,u]:
            if monotonic()>start+90: break
            cap = 90-blocks[i][1]-blocks[j][1]-t[0]-u[0]
            out[cover(a,b,cap)] += 1
print("cross-cover decisions",dict(out),"seconds",round(monotonic()-start,2),flush=True)

# An order-independent diagnostic of the near miss, which had one
# AP6 despite 91 blue edges. Test whether any reordering can eliminate
# even that copy by looking at the complete graph on its vertices.
seed = int("9983f5ea77f533bddeeffbbbfdff5bfeaea5fbbdbffc2f377f7fffa1def2b8eefef8fff800",16)
E = {p:v for v,p in enumerate(combinations(range(25),2),1)}
blue = {p for p,v in E.items() if not (seed>>(v-1)&1)}
K6 = [T for T in combinations(range(25),6) if all(p in blue for p in combinations(T,2))]
print("seed unordered blue K6s (1-based)",[tuple(x+1 for x in T) for T in K6],flush=True)

# Propagate certified lower bounds not just on vertex degree, but on
# every *red pair's* union of blue neighbors. For any red ij, its common
# red neighborhood has <=12 vertices. For a red triangle the bound is 5.
# Generate violated cardinality constraints lazily on candidate colorings.
# Primary relaxation is exact for AP6 and enforces a red K5 by separation.
def staircase(n):
    E = {p:v for v,p in enumerate(combinations(range(n),2),1)}
    top = len(E)
    C = []
    def gate(a,b,mul):
        nonlocal top
        if not a or not b: return 0 if mul else a or b
        top += 1
        if mul: C.extend(([-top,a],[-top,b],[top,-a,-b]))
        else: C.extend(([top,-a],[top,-b],[-top,a,b]))
        return top
    T = E
    for r in range(4):
        U = {}
        for v in range(n):
            seen = 0
            scan = ((i,v) for i in range(v)) if r%2==0 else ((v,j) for j in reversed(range(v+1,n)))
            for p in scan:
                if p not in T: continue
                z = gate(seen,T[p],True)
                if z: U[p]=z
                seen = gate(seen,T[p],False)
        T = U
    C.extend([-v] for v in T.values())
    for i in range(n):
        xs = [E[min(i,j),max(i,j)] for j in range(n) if j!=i]
        enc = CardEnc.atleast(xs,bound=n-19,top_id=top,encoding=EncType.seqcounter)
        top = max(top,enc.nv)
        C.extend(enc.clauses)
    return E,C,top

def search(n,hint,deadline):
    E,C,top = staircase(n)
    # First include cliques in short intervals, plus all cliques
    # already red in a deterministic near-seed perturbation.
    from random import Random
    rng = Random(42212)
    C.extend([E[p] for p in combinations(A,2)] for A in combinations(range(n),5)
             if A[-1]-A[0]<=12 or rng.randrange(25)==0)
    introduced = set()
    rounds = nk = np = 0
    with Solver(name="g4",bootstrap_with=C,with_proof=True) as s:
        s.set_phases([-v if hint>>(v-1)&1 else v for v in E.values()])
        while monotonic()<deadline:
            s.conf_budget(13000)
            ans = s.solve_limited()
            if ans is None: continue
            if ans is False:
                print("unrestricted",n,"returned UNSAT; replay needed; no equality claim",flush=True)
                break
            rounds+=1
            pos = set(s.get_model())
            red = {p for p,v in E.items() if v not in pos}
            R = [0]*n
            for i,j in red:
                R[i]|=1<<j
                R[j]|=1<<i
            bad = [A for A in combinations(range(n),5) if all(p in red for p in combinations(A,2))]
            if not bad:
                ap = sum(all(p not in red for p in ((a,f),(b,f),(b,e),(c,e),(c,d)))
                         for a,b,c,d,e,f in combinations(range(n),6))
                m = sum(1<<(E[p]-1) for p in red)
                print("DIRECT",n,hex(m),"red K5",len(bad),"/",comb(n,5),"blue AP6",ap,"/",comb(n,6),flush=True)
                assert ap==0
                return m
            nk += len(bad)
            s.append_formula([[E[p] for p in combinations(A,2)] for A in bad])
            viol = sorted(((R[i]&R[j]).bit_count(),i,j) for i,j in red
                          if (i,j) not in introduced and (R[i]&R[j]).bit_count()>12)
            for _,i,j in viol[-4:]:
                introduced.add((i,j))
                ys = []
                for v in range(n):
                    if v in (i,j): continue
                    a,b = E[min(i,v),max(i,v)],E[min(j,v),max(j,v)]
                    top+=1
                    ys.append(top)
                    s.add_clause([-top,a,b])
                enc = CardEnc.atleast(ys,bound=n-14,top_id=top,encoding=EncType.seqcounter)
                top = max(top,enc.nv)
                s.append_formula([[E[i,j],*c] for c in enc.clauses])
                np+=1
        print("lazy unrestricted",n,"relaxation models",rounds,"clique cuts",nk,
              "pair union cardinalities",np,"conflicts",s.accum_stats()["conflicts"],flush=True)

m = search(25,seed,min(start+250,monotonic()+145))
if m is not None:
    oldred = {p for p,v in E.items() if m>>(v-1)&1}
    hint = sum(1<<t for t,p in enumerate(combinations(range(26),2)) if p in oldred or p[1]==25)
    search(26,hint,start+282)
```
