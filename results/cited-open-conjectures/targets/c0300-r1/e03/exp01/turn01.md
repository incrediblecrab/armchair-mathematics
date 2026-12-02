```python
from collections import Counter
from fractions import Fraction as F
from functools import lru_cache
from itertools import combinations, permutations
from math import lcm
import networkx as nx
import numpy as np
from scipy.optimize import linprog
from scipy.sparse import block_diag, csc_matrix, hstack

parents = []
G = nx.Graph([(0,2),(0,3),(1,2),(1,3),(0,4),(4,5),(5,1),(2,6),(6,7),(7,3)])
parents.append(("B8", G, [set(map(int,s)) for s in "016 017 056 147 234 235 247 356".split()]))
G = nx.Graph([(0,1),(0,4),(1,6),(2,3),(2,5),(3,7),(4,5),(4,7),(5,6),(6,7),
              (0,8),(8,9),(9,1),(2,10),(10,11),(11,3)])
rows = [set(map(int,s)) for s in "124 135 036 246 346 127 057 057".split()]
parents.append(("B12", G, [s | {i for i,v in enumerate((1,0,3,2),8) if v in s} for s in rows]))
G = nx.Graph([(0,1)])
for a in (2,8):
    b,u,v,c,d = range(a+1,a+6)
    G.add_edges_from([(a,u),(u,b),(a,v),(v,b),(a,c),(c,d),(d,b),(0,u),(1,v)])
rows = []
for hub, letters in [(0,"vc"),(0,"ab"),(0,"ad"),(1,"ud"),(1,"ab"),(1,"bc"),(None,"uvc"),(None,"uvd")]:
    rows.append(({hub} if hub is not None else set()) |
                {a+"abuvcd".index(ch) for a in (2,8) for ch in letters})
parents.append(("R14", G, rows))

patches = {3:[], 4:[]}
raw = Counter()
for name,G,rows in parents:
    assert nx.check_planarity(G)[0] and max(dict(G.degree()).values()) == 3 and not any(nx.triangles(G).values())
    assert all(sum(v in s for s in rows)==3 for v in G)
    assert all(not any(x in s and y in s for x,y in G.edges) for s in rows)
    cubic = sorted(v for v in G if G.degree(v)==3)
    cuts = [(v,) for v in cubic] + [(v,w) for v,w in combinations(cubic,2) if G.has_edge(v,w)]
    cases = [(cut, sorted(set.union(*(set(G[v]) for v in cut))-set(cut))) for cut in cuts]
    free = sorted(v for v in G if G.degree(v)<=2)
    cases += [((),list(P)) for k in (3,4) for P in combinations(free,k)]
    for cut,P in cases:
        k = len(P)
        assert k in (3,4)
        V = sorted(set(G)-set(cut))
        H = nx.convert_node_labels_to_integers(G.subgraph(V).copy(),ordering="sorted")
        if not nx.is_connected(H):
            continue
        ports = tuple(V.index(v) for v in P)
        assert all(H.degree(v)<=2 for v in ports)
        cone = H.copy()
        cone.add_edges_from((len(V),v) for v in ports)
        if not nx.check_planarity(cone)[0]:
            continue
        nx.set_node_attributes(H, {v:v in ports for v in H}, "port")
        raw[name,k] += 1
        if any(nx.is_isomorphic(H,B["H"],node_match=lambda a,b:a["port"]==b["port"]) for B in patches[k]):
            continue
        n = len(V)
        nb = [sum(1<<w for w in H[v]) for v in range(n)]
        sets = [0]
        for v in range(n):
            sets += [s | (1<<v) for s in sets if not (s & nb[v])]
        def mask(s):
            return sum(((s>>v)&1)<<i for i,v in enumerate(ports))
        masks = sorted({mask(s) for s in sets})
        rr,cc = [],[]
        for j,s in enumerate(sets):
            r = [v for v in range(n) if (s>>v)&1] + [n+masks.index(mask(s))]
            rr.extend(r)
            cc.extend([j]*len(r))
        M = csc_matrix((np.ones(len(rr),dtype=np.int64),(rr,cc)),shape=(n+len(masks),len(sets)))
        inherited = [sum((v in s)<<i for i,v in enumerate(P)) for s in rows]
        patches[k].append(dict(name=(name,cut,tuple(P)),H=H,n=n,P=ports,S=sets,m=masks,M=M,
                               fixed=inherited,branch=sum(H.degree(v)+(v in ports)==3 for v in H)))
print("Connected cofacial patches before marked isomorphism:",sorted(raw.items()))
print("Representatives:",{k:[A["name"] for A in arr] for k,arr in patches.items()},flush=True)

def mwis(G,w):
    nb = [sum(1<<u for u in G[v]) for v in range(len(G))]
    @lru_cache(None)
    def dp(S):
        if not S:
            return 0
        b = S & -S
        i = b.bit_length()-1
        return max(dp(S^b),w[i]+dp((S^b)&~nb[i]))
    return dp((1<<len(G))-1)

def match_fixed(left,right,permute):
    possible = {0}
    for a in left:
        slots = [1<<i for i,b in enumerate(right) if not (permute[a]&b)]
        possible = {s|t for s in possible for t in slots if not (s&t)}
        if not possible:
            return False
    return True

def exact_join(A,B,G,permute):
    n,m = A["n"],B["n"]
    C = block_diag((A["M"],B["M"]),format="csc")
    offset = A["M"].shape[0]
    pairs = [(i,j) for i,a in enumerate(A["m"]) for j,b in enumerate(B["m"]) if not (permute[a]&b)]
    rr = [r for i,j in pairs for r in (n+i,offset+m+j)]
    cc = np.repeat(np.arange(len(pairs)),2)
    Z = csc_matrix((-np.ones(len(rr),dtype=np.int64),(rr,cc)),shape=(C.shape[0],len(pairs)))
    M = hstack([C,Z],format="csc")
    rhs = [3]*n+[0]*len(A["m"])+[3]*m+[0]*len(B["m"])
    c = np.zeros(M.shape[1])
    c[:len(A["S"])] = 1
    # Minimize active mass with inclusion mass 3 at each vertex.
    # An optimum <= 8 is completed to mass 8 by the empty/empty outcome.
    sol = linprog(c,A_eq=M,b_eq=rhs,bounds=(0,None),method="highs-ds")
    assert sol.success, sol.message
    support = np.flatnonzero(sol.x>1e-10)
    q = [F(float(sol.x[j])).limit_denominator(10**6) for j in support]
    D = lcm(*(x.denominator for x in q))
    num = [int(x*D) for x in q]
    lhs = [0]*len(rhs)
    for j,t in zip(support,num):
        assert t>=0
        for h in range(M.indptr[j],M.indptr[j+1]):
            lhs[M.indices[h]] += int(M.data[h])*t
    assert lhs == [x*D for x in rhs], "primal reconstruction failed"
    ns,nt = len(A["S"]),len(B["S"])
    mass = F(sum(t for j,t in zip(support,num) if j<ns),D)
    y = sol.eqlin.marginals
    dual = [max(F(0),F(float(x)).limit_denominator(10**6)) for x in list(y[:n])+list(y[offset:offset+m])]
    E = lcm(*(x.denominator for x in dual))
    w = [int(x*E) for x in dual]
    best = mwis(G,w)
    assert best>0 and F(sum(w),best)==mass/3, "independent exact lower bound disagrees"
    cert = (D,[(A["S"][j],t) for j,t in zip(support,num) if j<ns],
            [(B["S"][j-ns],t) for j,t in zip(support,num) if ns<=j<ns+nt],
            [(A["m"][pairs[j-ns-nt][0]],B["m"][pairs[j-ns-nt][1]],t)
             for j,t in zip(support,num) if j>=ns+nt])
    return mass/3,w,best,cert

hist, fixed_fail, direct11, skipped = Counter(), Counter(), Counter(), Counter()
example = None
for k,arr in patches.items():
    for i,A in enumerate(arr):
        for B in arr[i:]:
            if A["branch"]+B["branch"]<12:
                continue
            n = A["n"]
            H = nx.disjoint_union(nx.empty_graph(n),nx.empty_graph(B["n"]))
            H.add_edges_from(A["H"].edges)
            H.add_edges_from((n+v,n+w) for v,w in B["H"].edges)
            for f in permutations(range(k)):
                G = H.copy()
                G.add_edges_from((v,n+B["P"][f[h]]) for h,v in enumerate(A["P"]))
                if not nx.check_planarity(G)[0]:
                    skipped[k] += 1
                    continue
                assert not any(nx.triangles(G).values()) and max(dict(G.degree()).values())==3
                cubic = [v for v in G if G.degree(v)==3]
                assert len(cubic)==A["branch"]+B["branch"]>=12
                big = max(map(len,nx.connected_components(G.subgraph(cubic))))
                pm = [sum(((a>>h)&1)<<f[h] for h in range(k)) for a in range(1<<k)]
                fixed = match_fixed(A["fixed"],B["fixed"],pm)
                chi,w,best,cert = exact_join(A,B,G,pm)
                hist[k,chi] += 1
                fixed_fail[k] += int(not fixed)
                direct11[k] += int(big>=11)
                if 8*best<3*sum(w):
                    print("STRICT",A["name"],B["name"],f,"edges",sorted(G.edges()),"w",w,
                          "W",sum(w),"A",best,"n",len(G),"cubic",len(cubic),"chi",chi,flush=True)
                    raise SystemExit
                rank = (not fixed,big>=11,chi,-len(G))
                if example is None or rank>example[0]:
                    example = (rank,A["name"],B["name"],f,A["P"],B["P"],sorted(G.edges()),len(cubic),
                               big,chi,w,best,mwis(G,[1]*len(G)),cert)
print("Exact chi_f histogram (port count, value, number of planar matchings):",
      [(k,str(v),c) for (k,v),c in sorted(hist.items())])
print("Inherited eight-row distributions incompatible:",dict(fixed_fail),
      "direct cubic component >=11:",dict(direct11),"nonplanar permutations excluded:",dict(skipped))
print("Representative (rank, patches, matching, ports, edges, #cubic, largest direct component, chi, w, A, alpha, primal):")
print(example)
```
