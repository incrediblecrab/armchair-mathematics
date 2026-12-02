```python
from collections import Counter
from fractions import Fraction
from functools import lru_cache
from itertools import combinations, permutations
from math import lcm
from random import Random
from time import monotonic
import networkx as nx
import numpy as np
from scipy.optimize import linprog
from scipy.sparse import csc_matrix

start = monotonic()
parents = []
def triples(text):
    return [set(map(int,s)) for s in text.split()]

B8 = nx.Graph([(0,2),(0,3),(1,2),(1,3),(0,4),(4,5),(5,1),(2,6),(6,7),(7,3)])
parents.append(("B8",B8,triples("016 017 056 147 234 235 247 356")))
B12 = nx.Graph([(0,1),(0,4),(1,6),(2,3),(2,5),(3,7),(4,5),(4,7),(5,6),(6,7),
                (0,8),(8,9),(9,1),(2,10),(10,11),(11,3)])
rows = [s | {i for i,v in enumerate((1,0,3,2),8) if v in s}
        for s in triples("124 135 036 246 346 127 057 057")]
parents.append(("B12",B12,rows))
R = nx.Graph([(0,1)])
for a in (2,8):
    b,u,v,c,d = range(a+1,a+6)
    R.add_edges_from([(a,u),(u,b),(a,v),(v,b),(a,c),(c,d),(d,b),(0,u),(1,v)])
rows = [({h} if h is not None else set()) |
        {a+"abuvcd".index(ch) for a in (2,8) for ch in s}
        for h,s in [(0,"vc"),(0,"ab"),(0,"ad"),(1,"ud"),(1,"ab"),(1,"bc"),(None,"uvc"),(None,"uvd")]]
parents.append(("R14",R,rows))

# Each palette is an exact local LP point: the eight rows have mass 1/8.
colors = [m for m in range(256) if m.bit_count()==3]
def masks(C,P):
    return tuple(sum(((C[v]>>i)&1)<<j for j,v in enumerate(P)) for i in range(8))

def palettes(H,P,initial):
    rng = Random(92317)
    C = list(initial)
    pool = {}
    order = list(H)
    for t in range(32):
        assert all(m.bit_count()==3 for m in C) and all(not C[u]&C[v] for u,v in H.edges)
        pool.setdefault(tuple(sorted(masks(C,P))),tuple(C))
        if t%8==7:
            C = list(initial)
        for sweep in range(3):
            rng.shuffle(order)
            for v in order:
                used = 0
                for u in H[v]:
                    used |= C[u]
                C[v] = rng.choice([m for m in colors if not m&used])
    return list(pool.items())

patches = {3:[],4:[]}
raw = Counter()
for name,G,rows in parents:
    assert nx.check_planarity(G)[0] and not any(nx.triangles(G).values())
    assert all(sum(v in s for s in rows)==3 for v in G)
    assert all(not any(u in s and v in s for u,v in G.edges) for s in rows)
    cubic = sorted(v for v in G if G.degree(v)==3)
    cuts = [(v,) for v in cubic]+[(u,v) for u,v in combinations(cubic,2) if G.has_edge(u,v)]
    cases = [(cut,sorted(set().union(*(G[v] for v in cut))-set(cut))) for cut in cuts]
    free = sorted(v for v in G if G.degree(v)<=2)
    cases += [((),P) for k in (3,4) for P in combinations(free,k)]
    for cut,P0 in cases:
        k = len(P0)
        V = sorted(set(G)-set(cut))
        H = nx.relabel_nodes(G.subgraph(V),dict(zip(V,range(len(V)))),copy=True)
        if not nx.is_connected(H):
            continue
        P = tuple(V.index(v) for v in P0)
        assert k in patches and all(H.degree(v)<=2 for v in P)
        cone = H.copy()
        cone.add_edges_from((len(V),v) for v in P)
        if not nx.check_planarity(cone)[0]:
            continue
        nx.set_node_attributes(H,{v:v in P for v in H},"p")
        raw[name,k] += 1
        if any(nx.is_isomorphic(H,A["H"],node_match=lambda x,y:x["p"]==y["p"]) for A in patches[k]):
            continue
        C = tuple(sum((v in s)<<i for i,s in enumerate(rows)) for v in V)
        patches[k].append(dict(H=H,P=P,n=len(V),name=(name,cut,tuple(P0)),
                               pool=palettes(H,P,C),b=sum(H.degree(v)+(v in P)==3 for v in H)))
print("Raw connected cofacial patches:",sorted(raw.items()),
      "marked representatives:",{k:len(L) for k,L in patches.items()},flush=True)

@lru_cache(maxsize=32768)
def pair_rows(a,b):
    # A perfect matching supplies the coupling variables, in multiples of 1/8.
    options = [sum(1<<j for j,t in enumerate(b) if not s&t) for s in a]
    order = sorted(range(8),key=lambda i:options[i].bit_count())
    @lru_cache(None)
    def rec(used):
        d = used.bit_count()
        if d==8:
            return ()
        z = options[order[d]] & ~used
        while z:
            bit = z & -z
            tail = rec(used|bit)
            if tail is not None:
                return (bit.bit_length()-1,)+tail
            z ^= bit
        return None
    t = rec(0)
    if t is None:
        return None
    ans = [0]*8
    for i,j in zip(order,t):
        ans[i]=j
    return tuple(ans)

def palette_test(A,B,pm):
    for i,(a,C) in enumerate(A["pool"]):
        aa = tuple(sorted(pm[s] for s in a))
        for j,(b,D) in enumerate(B["pool"]):
            if pair_rows(aa,b) is not None:
                perm = pair_rows(tuple(pm[s] for s in masks(C,A["P"])),masks(D,B["P"]))
                assert perm is not None
                cert = C+tuple(sum(((m>>q)&1)<<t for t,q in enumerate(perm)) for m in D)
                return ("inherited" if i==j==0 else "reconfigured"),cert
    return None,None

def independent_sets(A):
    if "ind" not in A:
        sets = [0]
        for v in range(A["n"]):
            nb = sum(1<<u for u in A["H"][v])
            sets += [s|(1<<v) for s in sets if not s&nb]
        A["ind"] = [(s,sum(((s>>v)&1)<<h for h,v in enumerate(A["P"]))) for s in sets]
    return A["ind"]

def obstruction(G):
    n = len(G)
    maximal = list(nx.find_cliques(nx.complement(G)))
    M = np.zeros((len(maximal),n),dtype=np.int8)
    for i,I in enumerate(maximal):
        M[i,I]=1
    sol = linprog(-np.ones(n),A_ub=M,b_ub=np.ones(len(maximal)),bounds=(0,None),method="highs-ds")
    assert sol.success
    q = [Fraction(float(t)).limit_denominator(10**6) for t in sol.x]
    D = lcm(*(x.denominator for x in q))
    w = [int(x*D) for x in q]
    nb = [sum(1<<u for u in G[v]) for v in range(n)]
    @lru_cache(None)
    def dp(s):
        if not s:
            return 0
        b = s & -s
        v = b.bit_length()-1
        return max(dp(s^b),w[v]+dp((s^b)&~nb[v]))
    best = dp((1<<n)-1)
    assert min(w)>=0 and 8*best<3*sum(w), ("No exact strict witness",w,best)
    return w,best

def unrestricted(A,B,pm,G):
    # Scale probabilities by 8. Normalize the left side; the mask equations
    # then normalize the coupling and the right side to the same mass.
    L,T = independent_sets(A),independent_sets(B)
    la,lb = sorted({a for s,a in L}),sorted({b for s,b in T})
    n,m = A["n"],B["n"]
    ra,rb = 1+n+m,1+n+m+len(la)
    nr = rb+len(lb)
    cols,desc = [],[]
    for side,sets in enumerate((L,T)):
        for s,a in sets:
            vrows = [(1 if side==0 else 1+n)+v for v in range((n,m)[side]) if (s>>v)&1]
            rows = ([0] if side==0 else []) + vrows + [ra+la.index(a) if side==0 else rb+lb.index(a)]
            cols.append([(r,1) for r in rows])
            desc.append(("LR"[side],s))
    for i,a in enumerate(la):
        for j,b in enumerate(lb):
            if not pm[a]&b:
                cols.append([(ra+i,-1),(rb+j,-1)])
                desc.append(("Z",a,b))
    rr,cc,vv = zip(*[(r,j,t) for j,col in enumerate(cols) for r,t in col])
    M = csc_matrix((vv,(rr,cc)),shape=(nr,len(cols)))
    rhs = [8]+[3]*(n+m)+[0]*(len(la)+len(lb))
    sol = linprog(np.zeros(len(cols)),A_eq=M,b_eq=rhs,bounds=(0,None),method="highs-ds")
    if sol.status==2:
        w,best = obstruction(G)
        print("STRICT",A["name"],B["name"],"edges",sorted(G.edges()),"w",w,
              "W",sum(w),"A",best,"8A",8*best,"3W",3*sum(w),flush=True)
        raise SystemExit
    assert sol.success,sol.message
    support = np.flatnonzero(sol.x>0)
    q = [Fraction(float(sol.x[j])).limit_denominator(10**7) for j in support]
    def verified(q):
        lhs = [Fraction(0)]*nr
        for j,x in zip(support,q):
            for r,t in cols[j]:
                lhs[r] += t*x
        return min(q)>=0 and lhs==rhs
    if not verified(q):
        import sympy as sp
        V = sp.Matrix(M[:,support].toarray())
        x,parameters = V.gauss_jordan_solve(sp.Matrix(rhs))
        assert not len(parameters)
        q = [Fraction(int(t.p),int(t.q)) for t in x]
        assert verified(q)
    return [(desc[j],str(x/8)) for j,x in zip(support,q) if x]

counts,excluded,large = Counter(),Counter(),Counter()
example = None
for k,arr in patches.items():
    for i,A in enumerate(arr):
        for B in arr[i:]:
            if A["b"]+B["b"]<12:
                continue
            n = A["n"]
            H = nx.Graph()
            H.add_nodes_from(range(n+B["n"]))
            H.add_edges_from(A["H"].edges)
            H.add_edges_from((n+u,n+v) for u,v in B["H"].edges)
            for f in permutations(range(k)):
                G = H.copy()
                G.add_edges_from((v,n+B["P"][f[h]]) for h,v in enumerate(A["P"]))
                if not nx.check_planarity(G)[0]:
                    excluded[k]+=1
                    continue
                cubic = [v for v in G if G.degree(v)==3]
                assert len(cubic)==A["b"]+B["b"]>=12 and max(dict(G.degree()).values())==3
                assert not any(nx.triangles(G).values())
                big = max(map(len,nx.connected_components(G.subgraph(cubic))))
                pm = tuple(sum(((a>>h)&1)<<f[h] for h in range(k)) for a in range(1<<k))
                stage,cert = palette_test(A,B,pm)
                if stage is None:
                    stage,cert = "unrestricted LP",unrestricted(A,B,pm,G)
                else:
                    assert all(c.bit_count()==3 for c in cert) and all(not cert[u]&cert[v] for u,v in G.edges)
                counts[k,stage]+=1
                large[k]+=int(big>=11)
                rank = (stage!="inherited",big>=11,stage=="unrestricted LP",-len(G))
                if example is None or rank>example[0]:
                    example = (rank,stage,A["name"],B["name"],f,len(cubic),big,sorted(G.edges()),cert)
        print("Completed",k,"ports, left representative",i+1,"/",len(arr),
              "cumulative",dict(counts),"seconds",round(monotonic()-start,1),flush=True)
print("FINAL exact feasible counts",sorted(counts.items()),"nonplanar",dict(excluded),
      "largest direct cubic component >=11",dict(large))
print("Representative; palette integers use color bits 0..7, or LP entries are probabilities:",example)
```
