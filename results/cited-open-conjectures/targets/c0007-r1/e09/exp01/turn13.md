```python
from itertools import combinations, permutations, combinations_with_replacement
from collections import Counter, defaultdict
from functools import lru_cache
from time import monotonic
import networkx as nx
from pysat.solvers import Solver

# Split the original hypothesis on whether ANY red-triangle-free 12-set
# exists. Test the branch with none. Here two non-blue degree-six vertices
# cannot have a common blue neighbour: that would leave >=12 common red
# neighbours, necessarily red-triangle-free. Consequently the degree-six
# vertices form blue cliques, and their external blue neighbourhoods are
# disjoint between cliques. By turn 12 there are no singleton cliques.
start=monotonic()
B=tuple(range(6))
P=tuple(combinations(B,2))
atlas=[G for G in nx.graph_atlas_g() if len(G)==6]
def path(S):
    a,b,c,d,e,f=S
    return ((a,f),(b,f),(b,e),(c,e),(c,d))
@lru_cache(None)
def parts(k,n):
    if n<0:return ()
    if k==0:return ((),) if n==0 else ()
    return tuple((i,)+u for i in range(n+1) for u in parts(k-1,n-i))

rows=defaultdict(set)
profiles=Counter()
for G in atlas:  # red graph on the six blue neighbours of a low root
    r=G.number_of_edges()
    if not 3<=r<=11:continue
    if max(map(len,nx.find_cliques(G)))>=5 or max(map(len,nx.find_cliques(nx.complement(G))))>=5:continue
    if not any(all(any(G.has_edge(i,j) for i,j in path(S) if 6 not in (i,j))
                   for S in combinations(pi,6)) for pi in permutations(range(7))):continue
    red=[S for k in (2,3,4) for S in combinations(B,k)
         if all(G.has_edge(i,j) for i,j in combinations(S,2))]
    common={S:sum(all(G.has_edge(i,j) for i in S) for j in B if j not in S) for S in red}
    bluecommon={(i,j):1+sum(not G.has_edge(i,k) and not G.has_edge(j,k)
                              for k in B if k not in (i,j)) for i,j in G.edges()}
    auto=list(nx.isomorphism.GraphMatcher(G,G).isomorphisms_iter())
    for q in (23,24,25,26):
        seen=set()
        for z in parts(6,q-15-r): # z_i = global blue degree(i) - 6
            if z in seen:continue
            seen.update(tuple(z[f[i]] for i in B) for f in auto)
            low=tuple(i for i in B if z[i]==0)
            h=len(low)+1
            if not 2<=h<=5 or any(G.has_edge(i,j) for i,j in combinations(low,2)):continue
            if any(k>z[i]+z[j] for (i,j),k in bluecommon.items()):continue
            t=tuple(G.degree(i)+z[i] for i in B)
            if any(sum(t[i] for i in S)<18+common[S]-{2:11,3:5,4:0}[len(S)] for S in red):continue
            high=[i for i in B if z[i]]
            for b in (90,89):
                a=b-6-q
                if not 58<=a<=b-29:continue
                if any(a+sum(t[i] for i in S)+sum(not G.has_edge(*p) for p in combinations(S,2))
                       >62+4*k-max(0,k-4) for k in range(1,7) for S in combinations(B,k)):continue
                profiles[b,a,h]+=1
                # A row gives the entire high-neighbour multiset of root 0.
                # Record EXACT incidence on the low clique and global surplus.
                for perm in permutations(low):
                    desc=tuple(sorted((1+sum(1<<(j+1) for j,v in enumerate(perm) if not G.has_edge(i,v)),z[i])
                                      for i in high))
                    rows[b,h].add(desc)
print("locally feasible no-12-set profiles (budget,e(A),low clique size):",
      sorted(profiles.items()),flush=True)
print("distinct rooted frontier rows:",sorted((k,len(v)) for k,v in rows.items()),flush=True)

# Join h rooted rows into one whole clique. For each incidence class (S,z),
# *every* root in S must report the same multiplicity. There is then one
# shared collection of high vertices with precisely that incidence and degree.
# Keep the size and total surplus of the resulting frontier exactly.
def join(b,h):
    opts=rows[b,h]
    if not opts:return set(),0
    domains=[]
    for i in range(h):
        opts_i=set()
        for row in opts:
            vals=[]
            for S,d in row:
                if i and bool(S&1)!=bool(S&(1<<i)):S ^= 1|(1<<i)
                vals.append((S,d))
            opts_i.add(tuple(sorted(vals)))
        domains.append([Counter(o) for o in sorted(opts_i)])
    sep={}
    for i in range(h):
        for j in range(i):
            ix=defaultdict(set)
            for k,row in enumerate(domains[i]):
                sig=tuple(sorted((u,n) for u,n in row.items() if u[0]&(1<<j)))
                ix[sig].add(k)
            sep[i,j]=ix
    states=set()
    @lru_cache(None)
    def visit(i,previous):
        # previous is the union of the already chosen consistent row counters.
        union=dict(previous)
        if i==h:
            hist=Counter()
            for (S,d),n in union.items():hist[d]+=n
            states.add(tuple(sorted(hist.items())))
            return
        ids=None
        for j in range(i):
            sig=tuple(sorted((u,k) for u,k in union.items() if u[0]&(1<<i) and u[0]&(1<<j)))
            hits=sep[i,j].get(sig,set())
            ids=hits if ids is None else ids&hits
            if not ids:return
        for k in (range(len(domains[i])) if ids is None else ids):
            merged=union.copy()
            merged.update(domains[i][k])
            visit(i+1,tuple(sorted(merged.items())))
    visit(0,())
    return states,visit.cache_info().currsize

for b in (90,89):
    summary={}
    for h in range(2,6):
        states,n=join(b,h)
        # f: high frontier size; p: excess beyond degree SEVEN on it.
        summary[h]={(sum(k for d,k in H),sum((d-1)*k for d,k in H)) for H in states}
        print("budget, clique size, joins visited, frontier degree histograms, (f,p):",
              b,h,n,len(states),sorted(summary[h]),flush=True)
    # At most 4 low cliques (one representative of each is a red clique).
    # If exactly 4, every high vertex must be blue-complete to a low clique,
    # or it extends a red transversal. It can meet only that clique.
    # This gives exactly sum_h (7-h) high vertices, hence 28 total, not 25.
    options=[]
    for c in (1,2,3):
        for hs in combinations_with_replacement(range(2,6),c):
            m=sum(hs)
            states={(0,0)}
            for h in hs:
                states={(f+g,p+q) for f,p in states for g,q in summary[h]}
            # Residual vertices are ALL high, each of blue degree >=7.
            # Their excess over seven has a fixed nonnegative total.
            for f,p in states:
                free=25-m-f
                extra=2*b-7*25+m-p
                if free<0 or extra<0 or (free==0 and extra):continue
                # With three low cliques the uncovered vertices form a blue
                # clique: a red pair extends by three red representatives.
                if c==3 and free>5:continue
                options.append((hs,f,p,free,extra))
    print("budget",b,"surviving global no-12-set summaries",len(options),
          "by low-clique sizes",dict(sorted(Counter(o[0] for o in options).items())),flush=True)
    if len(options)<=50: print("exact surviving summaries",sorted(options),flush=True)
print("elapsed",round(monotonic()-start,1),flush=True)
```
