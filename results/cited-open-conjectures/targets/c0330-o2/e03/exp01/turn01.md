```python
from itertools import combinations
from collections import Counter
import networkx as nx

# Root at v of complement degree 7. X=N_F(v), |X|=7;
# D=N_G(v), |D|=s+2. A=G[X], B=F[D].
# Every x in X needs a common s-clique with v. Hence its missing
# D-neighborhood is contained in a two-vertex cover of B.
atlas = []
for a in nx.graph_atlas_g():
    if len(a) == 7:
        deg = [d for _, d in a.degree()]
        atlas.append((a.number_of_edges(), deg.count(0), deg.count(1),
                      max(map(len, nx.find_cliques(a)))))
Atypes = Counter(atlas)
assert sum(Atypes.values()) == 1044

def Dtemplates(s):
    t = s + 2
    for both in range(min(7,t-2)+1):
        for left in range(min(7-both,t-2-both)+1):
            for right in range(min(left,7-both,t-2-both-left)+1):
                for bridge in (0,1):
                    if left+both+bridge > 7:
                        continue
                    ed = [(0,1)] if bridge else []
                    j = 2
                    for typ,num in ((1,left),(2,right),(3,both)):
                        for i in range(j,j+num):
                            ed.extend((k,i) for k in (0,1) if typ & (1<<k))
                        j += num
                    if len(ed)<2:  # e(B)+floor(e_F(X,D)/2) >= 9
                        continue
                    adj = [0]*t
                    for i,j in ed:
                        adj[i] |= 1<<j
                        adj[j] |= 1<<i
                    covers = []
                    signatures = []
                    for i,j in combinations(range(t),2):
                        U = (1<<i)|(1<<j)
                        if all(U & ((1<<p)|(1<<q)) for p,q in ed):
                            covers.append(U)
                            c = (adj[i]&adj[j]).bit_count()
                            h = int(bool(adj[i] & (1<<j)))
                            l,r = sorted((adj[i].bit_count()-c-h,
                                          adj[j].bit_count()-c-h),reverse=True)
                            signatures.append((c,l,r,h))
                    sig = (both,left,right,bridge)
                    if sig != min(signatures):
                        continue
                    rows = {0}
                    for u in covers:
                        rows.update((u,u&-u,u^(u&-u)))
                    support = 0
                    for u in rows:
                        support |= u
                    if any(not a and not (support>>i&1) for i,a in enumerate(adj)):
                        continue
                    # An unhit D-leaf remains a leaf of F. A vertex of F
                    # cannot have two leaf neighbors: both would survive
                    # a witness repairing another incident edge. Here the
                    # only use is at a vertex of B with >=2 leaf neighbors;
                    # if its total degree is 2 and both stay leaves, repair
                    # an edge outside that P3 (none of its vertices can
                    # be omitted, since omitted vertices have degree >=5).
                    leafsets = Counter(a for a in adj if a.bit_count()==1)
                    if any(sum(a==key and not(support>>i&1)
                               for i,a in enumerate(adj))>1 for key in leafsets):
                        continue
                    yield sig, adj, ed, rows

def sieve(s):
    totals = Counter()
    retained = []
    for sig,adj,ed,rows in Dtemplates(s):
        totals['D'] += 1
        t = len(adj)
        active = sorted({i for u in rows for i in range(t) if u>>i&1})
        # For edge ij of B, its common clique needs >=q vertices from X
        # unless v together with the common D-neighborhood suffices.
        needs = set()
        for i,j in ed:
            common = ((1<<t)-1) & ~(adj[i]|adj[j])
            Bcommon = [(a,b) for a,b in ed if common>>a&1 and common>>b&1]
            tau = 0 if not Bcommon else (
                1 if any(all(k in edge for edge in Bcommon) for k in range(t)) else 2)
            alpha = common.bit_count() - tau
            if alpha+1<s:
                needs.add((s-alpha,(1<<i)|(1<<j)))
        qmax = max((q for q,_ in needs),default=0)

        # Upper bound on cut incidences: put columns Z at their capacity
        # and bound each row's contribution outside Z. For a common clique
        # of size q>=3 in X, those q rows all have A-degree >=2 and must
        # avoid the endpoints of the repaired B-edge.
        zs = [sum(1<<i for i in I) for k in range(3)
              for I in combinations(active,k)]
        bounds = []
        for z in zs:
            cap = sum(7-adj[i].bit_count() for i in active if z>>i&1)
            one = int(any(u&~z for u in rows))
            two = max((u&~z).bit_count() for u in rows)
            loss = max((q*(two-max((u&~z).bit_count() for u in rows if not u&ends))
                        for q,ends in needs if q>=3),default=0)
            bounds.append((cap,one,two,loss))
        passed = 0
        for (e,z,o,w),mult in Atypes.items():
            if w<qmax:
                continue
            cutmin = 9+e-len(ed)
            if all(cap+o*one+(7-z-o)*two-loss>=cutmin
                   for cap,one,two,loss in bounds):
                passed += mult
        if passed:
            retained.append((sig,passed))
            totals['D_survive'] += 1
            totals['AXD_survive'] += passed
    return dict(totals),retained

for s in range(5,17):
    count, retained = sieve(s)
    print("s",s,count,"(both,left,right,bridge):#X-graphs",retained,flush=True)
```
