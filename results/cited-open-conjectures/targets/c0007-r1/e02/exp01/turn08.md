```python
from itertools import combinations
from collections import Counter, defaultdict
from time import monotonic
from math import comb
import networkx as nx
from pysat.solvers import Solver
from pysat.card import CardEnc, EncType

start = monotonic()
# At (19,4), the checked 13-vertex bound gives minimum blue degree 6.
# Four extremal-edge peeling passes give e_blue <= 4*19-10 = 66,
# so some v has blue degree exactly 6. Its 12 red neighbors H have
# no red triangle, no blue K6, >=28 red edges and red degrees <=5.
# Enumerate all such UNORDERED H before spending time on vertex orders.
def atlas(n):
    return [g for g in nx.graph_atlas_g() if len(g)==n]

def independent_sets(g):
    edges = [((1<<i)|(1<<j)) for i,j in g.edges()]
    return [s for s in range(1<<len(g)) if all(s&e!=e for e in edges)]

classes = defaultdict(list)
def catalogue(g):
    sig = (g.number_of_edges(), tuple(sorted(d for _,d in g.degree())),
           tuple(sorted(sum(1 for a,b in combinations(g[x],2)
                            for y in set(g[a])&set(g[b]) if y!=x) for x in g)))
    if not any(nx.is_isomorphic(g,h) for h in classes[sig]):
        classes[sig].append(g.copy())

# Anchor one red-degree-5 vertex (there is one since e_red >= 28).
# Its neighbors are an independent 5-set. The remaining six vertices
# induce an atlas graph G. Each of the five rows into G is independent.
for g in atlas(6):
    if any(nx.triangles(g).values()): continue
    ind = independent_sets(g)
    if max(s.bit_count() for s in ind)>4: continue
    rows = sorted((s for s in ind if s.bit_count()<=4),key=lambda s:(-s.bit_count(),s))
    deg = [g.degree(j) for j in range(6)]
    eg = g.number_of_edges()
    lower,upper = max(16,23-eg),min(20,25-eg)
    def visit(prefix,lo,total):
        rem = 5-len(prefix)
        if rem==0:
            if not lower<=total<=upper: return
            if any(s.bit_count()+sum(not (s&r) for r in prefix)>5 for s in ind): return
            h = nx.Graph()
            h.add_nodes_from(range(12))
            h.add_edges_from(g.edges())
            for i,r in enumerate(prefix,6):
                h.add_edge(11,i)
                h.add_edges_from((i,j) for j in range(6) if r>>j&1)
            catalogue(h)
            return
        for t in range(lo,len(rows)):
            r = rows[t]
            d = r.bit_count()
            if total+rem*d<lower: break
            if total+d>upper: continue
            js = [j for j in range(6) if r>>j&1]
            if any(deg[j]>=5 for j in js): continue
            for j in js: deg[j]+=1
            visit(prefix+[r],t,total+d)
            for j in js: deg[j]-=1
    visit([],0,0)
Hs = [h for group in classes.values() for h in group]
print("complete unordered 12-vertex relaxation:",len(Hs),
      "red edge histogram",dict(Counter(h.number_of_edges() for h in Hs)),
      "seconds",round(monotonic()-start,2),flush=True)

# The six BLUE neighbors U of v have no blue K5 (it would extend by v).
# Enumerate their red atlas graphs as well. If a pair in U is red,
# its common red neighbors in H must be independent in red H (size <=5).
# A red triangle in U must have no common red neighbor in H.
Us = []
for u in atlas(6):
    if max(s.bit_count() for s in independent_sets(u))>4: continue
    if any(all(u.has_edge(i,j) for i,j in combinations(A,2))
           for A in combinations(range(6),4)): continue
    Us.append(u)

def solve_cross(h,u,budget):
    # Positive x means BLUE. All edges except the 12-by-6 rectangle
    # are now fixed; impose the exact two unordered forbidden cliques.
    nv = 72
    x = lambda i,j: 1+6*i+j
    C = []
    limit = 66-(66-h.number_of_edges())-6-(15-u.number_of_edges())
    req = [max(0,6-(1+5-u.degree(j))) for j in range(6)]
    if sum(req)>limit: return False,None
    def card(lits,bound,upper):
        nonlocal nv
        enc = (CardEnc.atmost if upper else CardEnc.atleast)(
            lits,bound=bound,top_id=nv,encoding=EncType.seqcounter)
        nv = max(nv,enc.nv)
        C.extend(enc.clauses)
    card(list(range(1,73)),limit,True)
    for j in range(6):
        if req[j]: card([x(i,j) for i in range(12)],req[j],False)
    for j,k in u.edges():
        C.extend([x(a,j),x(a,k),x(b,j),x(b,k)] for a,b in h.edges())
    for A in combinations(range(6),3):
        if all(u.has_edge(i,j) for i,j in combinations(A,2)):
            C.extend([x(i,j) for j in A] for i in range(12))
    IH = [s for s in independent_sets(h) if s]
    IU = [s for s in independent_sets(u) if s]
    for a in IH:
        for b in IU:
            if a.bit_count()+b.bit_count()!=6: continue
            C.append([-x(i,j) for i in range(12) if a>>i&1
                      for j in range(6) if b>>j&1])
    with Solver(name="g4",bootstrap_with=C,with_proof=True) as S:
        S.conf_budget(budget)
        ans = S.solve_limited()
        if ans is True:
            pos = set(S.get_model())
            red = {(min(i,j),max(i,j)) for i,j in h.edges()}
            red.update((12+i,12+j) for i,j in (tuple(sorted(p)) for p in u.edges()))
            red.update((i,18) for i in range(12))
            red.update((i,12+j) for i in range(12) for j in range(6) if x(i,j) not in pos)
            return ans,red
        return ans,None

def order_attempt(red,deadline):
    n = 19
    V = range(n)
    pairs = list(combinations(V,2))
    E = {p:v for v,p in enumerate(pairs,1)}
    def lt(i,j):
        return E[i,j] if i<j else -E[j,i]
    C = []
    for a,b,c in combinations(V,3):
        x,y,z = E[a,b],E[b,c],E[a,c]
        C.extend(([-x,-y,z],[x,y,-z]))
    blue = set(pairs)-red
    assert len(blue)<=66
    assert not any(all(p in red for p in combinations(A,2)) for A in combinations(V,4))
    assert not any(all(p in blue for p in combinations(A,2)) for A in combinations(V,6))
    with Solver(name="g4",bootstrap_with=C,with_proof=True) as S:
        rounds = cuts = 0
        while monotonic()<deadline:
            S.conf_budget(18000)
            ans = S.solve_limited()
            if ans is False: return "unordered graph has no avoiding order",rounds,cuts,None
            if ans is None: continue
            rounds += 1
            pos = set(S.get_model())
            order = sorted(V,key=lambda v:sum(lt(w,v) in pos for w in V if w!=v))
            B = {(i,j) for i,j in pairs if tuple(sorted((order[i],order[j]))) in blue}
            bad = [A for A in combinations(V,6)
                   for a,b,c,d,e,f in [A]
                   if all(p in B for p in ((a,f),(b,f),(b,e),(c,e),(c,d)))]
            if not bad:
                m = sum(1<<t for t,p in enumerate(pairs) if p not in B)
                return "directly audited 19-vertex local model",rounds,cuts,hex(m)
            for A in bad:
                S.add_clause([-lt(order[i],order[j]) for i,j in zip(A,A[1:])])
            cuts += len(bad)
    return "order budget",rounds,cuts,None

# Favor sparse-blue H, and U's with enough red edges to leave a cross
# budget. Do not treat either a budget exhaustion or a conditional
# negative as an unrestricted proof at 19 or at 25.
Hs.sort(key=lambda h:-h.number_of_edges())
Us.sort(key=lambda u:abs(u.number_of_edges()-7))
print("six-vertex U types",len(Us),flush=True)
stats = Counter()
found = 0
end = start+260
for u in Us:
    if monotonic()>end: break
    for h in Hs:
        if monotonic()>end: break
        ans,red = solve_cross(h,u,3500)
        stats[str(ans)] += 1
        if ans is True and found<7:
            found += 1
            status,rounds,cuts,m = order_attempt(red,min(end,monotonic()+7))
            print("local unordered candidate",found,"e(H),e(U),blue total",
                  h.number_of_edges(),u.number_of_edges(),171-len(red),
                  status,rounds,cuts,m,flush=True)
            if m is not None: break
    else:
        continue
    if found and m is not None: break
print("19-vertex unordered cross searches",dict(stats),"of",len(Hs)*len(Us),
      "elapsed",round(monotonic()-start,1),flush=True)
```
