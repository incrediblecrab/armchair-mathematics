```python
from collections import Counter, defaultdict
from fractions import Fraction as F
from functools import lru_cache
from itertools import combinations, permutations
from math import gcd, lcm
from time import monotonic
import warnings
import networkx as nx
import numpy as np
from scipy.optimize import linprog

start = monotonic()
warnings.filterwarnings("ignore", message="The hashes produced for graphs without node or edge attributes.*")

B8 = nx.Graph([(0,2),(0,3),(1,2),(1,3),(0,4),(4,5),(5,1),(2,6),(6,7),(7,3)])
B12 = nx.Graph([(0,1),(0,4),(1,6),(2,3),(2,5),(3,7),(4,5),(4,7),(5,6),(6,7),
                (0,8),(8,9),(9,1),(2,10),(10,11),(11,3)])
def triples(s):
    return [set(map(int,t)) for t in s.split()]
parents = [
    ("B8",B8,triples("016 017 056 147 234 235 247 356")),
    ("B12",B12,[s | {i for i,v in enumerate((1,0,3,2),8) if v in s}
                for s in triples("124 135 036 246 346 127 057 057")])]
R = nx.Graph([(0,1)])
for a in (2,8):
    b,u,v,c,d = range(a+1,a+6)
    R.add_edges_from([(a,u),(u,b),(a,v),(v,b),(a,c),(c,d),(d,b),(0,u),(1,v)])
parents.append(("R14",R,[({h} if h is not None else set()) |
               {a+"abuvcd".index(ch) for a in (2,8) for ch in s}
               for h,s in [(0,"vc"),(0,"ab"),(0,"ad"),(1,"ud"),(1,"ab"),(1,"bc"),
                           (None,"uvc"),(None,"uvd")]]))

patches = {3:[],4:[]}
for name,G,rows in parents:
    assert all(sum(v in s for s in rows)==3 for v in G)
    assert all(not any(u in s and v in s for u,v in G.edges) for s in rows)
    cubic = sorted(v for v in G if G.degree(v)==3)
    cuts = [(v,) for v in cubic]+[(u,v) for u,v in combinations(cubic,2) if G.has_edge(u,v)]
    cases = [(t,sorted(set().union(*(G[v] for v in t))-set(t))) for t in cuts]
    free = sorted(set(G)-set(cubic))
    cases += [((),p) for k in (3,4) for p in combinations(free,k)]
    for cut,P0 in cases:
        k = len(P0)
        V = sorted(set(G)-set(cut))
        H = nx.relabel_nodes(G.subgraph(V),dict(zip(V,range(len(V)))),copy=True)
        if not nx.is_connected(H):
            continue
        P = tuple(V.index(v) for v in P0)
        cone = H.copy()
        cone.add_edges_from((len(V),v) for v in P)
        if not nx.check_planarity(cone)[0]:
            continue
        nx.set_node_attributes(H,{v:v in P for v in H},"p")
        if any(nx.is_isomorphic(H,B[0],node_match=lambda x,y:x["p"]==y["p"]) for B in patches[k]):
            continue
        profiles = tuple(sum((v in s)<<i for i,v in enumerate(P0)) for s in rows)
        patches[k].append((H,P,profiles,(name,cut,tuple(P0))))

def hall_deficit(a,b):
    # With either distribution fixed at eight equal atoms, this is the
    # exact number of atoms that cannot be matched, by Hall's theorem.
    neighbors = [sum((not (s&t))<<j for j,t in enumerate(b)) for s in a]
    union = [0]*256
    for s in range(1,256):
        bit = s & -s
        union[s] = union[s^bit] | neighbors[bit.bit_length()-1]
    d,h = max((s.bit_count()-union[s].bit_count(),s) for s in range(256))
    return d,h,union[h]

def scaled(vals):
    q = [F(float(t)).limit_denominator(10**7) for t in vals]
    den = lcm(*(x.denominator for x in q))
    return den,[int(x*den) for x in q]

def independent_opt(G,w):
    n = len(G)
    nb = [sum(1<<u for u in G[v]) for v in range(n)]
    @lru_cache(None)
    def rec(s):
        if not s:
            return 0
        v = max((i for i in range(n) if (s>>i)&1),key=lambda i:(s&nb[i]).bit_count())
        t = s^(1<<v)
        return max(rec(t),w[v]+rec(t&~nb[v]))
    return rec((1<<n)-1)

def optimum(G):
    n = len(G)
    sets = [tuple(sorted(I)) for I in nx.find_cliques(nx.complement(G))]
    M = np.zeros((len(sets),n),dtype=np.int8)
    for i,I in enumerate(sets):
        M[i,list(I)] = 1
    sol = linprog(-np.ones(n),A_ub=M,b_ub=np.ones(len(sets)),bounds=(0,None),method="highs-ds")
    assert sol.success,sol.message
    _,w = scaled(sol.x)
    div = gcd(*w)
    w = [t//div for t in w]
    A = independent_opt(G,w)
    assert min(w)>=0 and A>0
    chi = F(sum(w),A)
    den,mults = scaled(-sol.ineqlin.marginals)
    assert min(mults)>=0 and F(sum(mults),den)==chi
    rows = Counter({sum(1<<v for v in I):t for I,t in zip(sets,mults) if t})
    # Thin surplus by splitting atoms. The unnormalized optimal distribution
    # now has inclusion mass den at every vertex; its total mass is unchanged.
    for v in range(n):
        bit = 1<<v
        excess = sum(t for s,t in rows.items() if s&bit)-den
        assert excess>=0
        for s in list(rows):
            if not excess:
                break
            if s&bit:
                t = min(excess,rows[s])
                rows[s] -= t
                rows[s^bit] += t
                excess -= t
        assert not excess
    rows = +rows
    assert F(sum(rows.values()),den)==chi
    assert all(sum(t for s,t in rows.items() if (s>>v)&1)==den for v in G)
    assert all(all(not ((s>>u)&(s>>v)&1) for u,v in G.edges) for s in rows)
    return chi,w,A,den,rows,max(map(len,sets))

def check_coupling(rows,den,H,P,K,Q,f):
    # Convert the optimal joint rows to a rational solution of the specified
    # local LP, at exactly 3/8, and check its equations independently.
    n,m = len(H),len(K)
    L,T,Z = Counter(),Counter(),Counter()
    def mask(s,p):
        return sum(((s>>v)&1)<<i for i,v in enumerate(p))
    mass = Counter({s:3*t for s,t in rows.items()})
    pad = 8*den-sum(mass.values())
    assert pad>=0
    mass[0] += pad
    for s,t in mass.items():
        a,b = s&((1<<n)-1),s>>n
        L[a]+=t
        T[b]+=t
        z,y = mask(a,P),mask(b,Q)
        assert not any(((z>>i)&(y>>j)&1) for i,j in enumerate(f))
        Z[z,y]+=t
    assert sum(L.values())==sum(T.values())==sum(Z.values())==8*den
    for dist,J,p,index in ((L,H,P,0),(T,K,Q,1)):
        assert all(sum(t for s,t in dist.items() if (s>>v)&1)==3*den for v in J)
        assert all(all(not ((s>>u)&(s>>v)&1) for u,v in J.edges) for s in dist)
        local,transport = Counter(),Counter()
        for s,t in dist.items():
            local[mask(s,p)] += t
        for xy,t in Z.items():
            transport[xy[index]] += t
        assert local==transport

cache = defaultdict(list)
hist,unlabeled,deficits = Counter(),defaultdict(set),Counter()
example = None
for k,arr in patches.items():
    for idx,(H,P,a,aid) in enumerate(arr):
        n = len(H)
        for K,Q,b,bid in arr[idx:]:
            m = len(K)
            if sum(H.degree(v)+(v in P)==3 for v in H)+sum(K.degree(v)+(v in Q)==3 for v in K)<12:
                continue
            for f in permutations(range(k)):
                G = nx.Graph()
                G.add_nodes_from(range(n+m))
                G.add_edges_from(H.edges)
                G.add_edges_from((n+u,n+v) for u,v in K.edges)
                G.add_edges_from((v,n+Q[f[i]]) for i,v in enumerate(P))
                if not nx.check_planarity(G)[0]:
                    continue
                cubic = [v for v in G if G.degree(v)==3]
                assert len(cubic)>=12 and max(dict(G.degree()).values())==3 and not any(nx.triangles(G).values())
                key = nx.weisfeiler_lehman_graph_hash(G)
                for graph_id,(J,data) in enumerate(cache[key]):
                    gm = nx.isomorphism.GraphMatcher(J,G)
                    if gm.is_isomorphic():
                        phi = gm.mapping
                        break
                else:
                    graph_id = len(cache[key])
                    data = optimum(G)
                    cache[key].append((G,data))
                    phi = {v:v for v in G}
                chi,w,A,den,rr,alpha = data
                rows = {sum(1<<phi[v] for v in range(n+m) if (s>>v)&1):t for s,t in rr.items()}
                weights = [0]*(n+m)
                for v,t in enumerate(w):
                    weights[phi[v]]=t
                if 8*A<3*sum(weights):
                    assert independent_opt(G,weights)==A
                    print("STRICT",sorted(G.edges()),"weights",weights,"W",sum(weights),"A",A,flush=True)
                    raise SystemExit
                check_coupling(rows,den,H,P,K,Q,f)
                aa = [sum(((s>>i)&1)<<j for i,j in enumerate(f)) for s in a]
                d,S,T = hall_deficit(aa,b)
                hist[k,d,chi]+=1
                unlabeled[k,chi].add((key,graph_id))
                deficits[d]+=1
                if d:
                    rank = (chi,d,-len(G),-len(rows))
                    if example is None or rank>example[0]:
                        example = (rank,aid,bid,f,sorted(G.edges()),len(cubic),alpha,chi,weights,A,
                                   aa,b,[i for i in range(8) if (S>>i)&1],
                                   [j for j in range(8) if (T>>j)&1],
                                   sorted(rows.items()),sum(rows.values()))
        print("Finished",k,idx+1,"/",len(arr),"elapsed",round(monotonic()-start,1),flush=True)
        if monotonic()-start>235:
            print("PARTIAL",hist,flush=True)
            raise SystemExit
print("Exact histogram (ports, inherited Hall deficit in eighths, optimal chi, presentations):",
      [(k,d,str(c),x) for (k,d,c),x in sorted(hist.items())])
print("Nonisomorphic joins by ports and optimum:",[(k,str(c),len(ids)) for (k,c),ids in sorted(unlabeled.items())])
print("Global number of nonisomorphic joins:",sum(map(len,cache.values())))
print("Strongest inherited failure (rank, patches, matching, edges, #cubic, alpha, chi, w, A,"
      " mapped left masks, right masks, Hall left rows, all allowed right rows,"
      " optimal joint independent-set bitmasks with multiplicities, total multiplicity):",example)
```
