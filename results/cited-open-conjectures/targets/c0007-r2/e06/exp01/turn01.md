```python
from itertools import combinations as comb, permutations
from collections import Counter
import networkx as nx
from pysat.formula import IDPool
from pysat.solvers import Solver

M = 0xac6ddbb66dfbbdb7b696ffefbedf15bfaf9a25f3ffefbbfdf77af9ff7ffba07f3d0c

def thresholds(n, B):
    V = range(1, n+1)
    L = {j:min((i for i in V if (i,j) in B), default=n+1) for j in V}
    S = {i:min((j for j in V if (i,j) in B), default=n+1) for i in V}
    F = {i:max((j for j in V if (i,j) in B and L[j]<i), default=0) for i in V}
    C = {j:max((i for i in V if (i,j) in B and S[i]<j), default=0) for j in V}
    return dict(L=L,S=S,F=F,C=C)

def guard_cnf(n):
    pool, clauses = IDPool(), []
    one = pool.id("true")
    clauses.append([one])
    def le(X,v,t):
        if t < 0: return -one
        if t >= n+1: return one
        return pool.id((X,v,t))
    V = range(1,n+1)
    for X in "LSFC":
        for v in V:
            for t in range(n+1):
                clauses.append([-le(X,v,t), le(X,v,t+1)])
    edges = {}
    for i,j in comb(V,2):
        b = edges[i,j] = pool.id(("blue",i,j))
        guards = [le("L",j,i), le("S",i,j)]
        for p,q in [(-le("L",j,i-1),-le("F",i,j-1)),
                    (-le("S",i,j-1),-le("C",j,i-1)),
                    (le("F",i,j),le("C",j,i))]:
            u = pool.id()
            clauses.extend([[-p,u],[-q,u],[p,q,-u]])
            guards.append(u)
        clauses.extend([[-b,g] for g in guards])
        clauses.append([b]+[-g for g in guards])
    return clauses, edges, le

def direct(n,B):
    V = range(1,n+1)
    k5 = sum(all(p not in B for p in comb(s,2)) for s in comb(V,5))
    middles = Counter()
    for a,b,c,d,e,f in comb(V,6):
        if all(p in B for p in ((a,f),(b,f),(b,e),(c,e),(c,d))):
            middles[b,e] += 1
    return k5, middles

for n,mask in [(24,M),(25,(M<<24)|0xffddc0)]:
    V = range(1,n+1)
    pairs = list(comb(V,2))
    B = {p for k,p in enumerate(pairs) if not (mask>>k)&1}
    T = thresholds(n,B)
    L,S,F,C = (T[x] for x in "LSFC")
    D = {(i,j) for i,j in pairs if i>=L[j] and j>=S[i]
         and (i==L[j] or j<=F[i]) and (j==S[i] or i<=C[j])
         and (j>=F[i] or i>=C[j])}
    k0,m0 = direct(n,B)
    k1,m1 = direct(n,D)
    assert B-D == set(m0) == {(i,j) for i,j in B if j<F[i] and i<C[j]}
    assert not m1
    if n==24: assert not k0 and not m0 and B<=D and not k1
    clauses, edges, le = guard_cnf(n)
    units = [[le(x,v,t) if T[x][v]<=t else -le(x,v,t)]
             for x in "LSFC" for v in V for t in range(n+1)]
    with Solver(name="g4",bootstrap_with=clauses+units) as s:
        assert s.solve()
        model = set(s.get_model())
        assert {p for p,u in edges.items() if u in model} == D
        s.add_clause([-u if p in D else u for p,u in edges.items()])
        assert not s.solve()
    completed_mask = sum(1<<k for k,p in enumerate(pairs) if p not in D)
    print("n",n,"original (red edges,K5,AP6)",(mask.bit_count(),k0,sum(m0.values())),
          "middle multiplicities",dict(m0),"blue lost",sorted(B-D),"blue gained",sorted(D-B),
          "completion (red edges,K5,AP6)",(completed_mask.bit_count(),k1,sum(m1.values())),
          "completion mask",hex(completed_mask),flush=True)

# Reconstruct the 213 profiles rather than assuming an unprovided list.
# A pivot of red degree d has d red neighbours A and m other vertices H.
# For outsider i, w[i] counts its blue edges into A.
def floor_red(t):
    return (t-4)*(t-5)//2 if t>=6 else 0

def shapes(m,d,common_cap):
    for H in nx.graph_atlas_g():
        if len(H)!=m: continue
        H = nx.convert_node_labels_to_integers(H)
        V = tuple(range(m))
        deg = tuple(H.degree(i) for i in V)
        subsets, requirements = [], []
        for r in range(1,m+1):
            for U in comb(V,r):
                h = sum(H.has_edge(i,j) for i,j in comb(U,2))
                # The pivot has no red edge into H.
                if h<floor_red(r+1): break
                subsets.append((U,h))
                if h!=r*(r-1)//2: continue
                if r not in common_cap: break
                common_H = sum(all(H.has_edge(i,j) for i in U) for j in V)
                # At least d-sum(w_i) vertices of A are red to all of U.
                requirements.append((U,max(sum(deg[i] for i in U),
                                             d+common_H-common_cap[r])))
            else: continue
            break
        else:
            yield H,deg,subsets,requirements

# Bound the red edges on the 18-side (a K4/AP6 avoider).
# A triangle-free side on 12 has <=29 red edges: 30 would force
# 5-regularity. A shortest odd cycle of length g would have 5g<=24
# by counting its incident degrees (each outsider has <=2 neighbours
# on it); bipartiteness instead gives a blue clique of size >=6.
amax = 90  # maximum degree <=10
for d,side_cap in [(11,27),(12,29)]:
    m = 17-d
    bounds = []
    for H,deg,subs,req in shapes(m,d,{1:d,2:5,3:0}):
        dp = [0]*(1<<m)
        for U,bound in req:
            bits = sum(1<<i for i in U)
            for x in range(1<<m):
                if x&bits==bits:
                    dp[x] = max(dp[x],dp[x^bits]+bound)
        bounds.append(d+side_cap+d*m+H.number_of_edges()-dp[-1])
    amax = max(amax,max(bounds))
    print("18-side max-degree",d,"partition upper bound",max(bounds),flush=True)

def compositions(total,n):
    if n==1:
        yield (total,)
    else:
        for i in range(total+1):
            for rest in compositions(total-i,n-1):
                yield (i,)+rest

six = list(shapes(6,18,{1:18,2:12,3:5,4:0}))
for e in range(225,212,-1):
    out = []
    for H,deg,subs,req in six:
        h = H.number_of_edges()
        autos = list(nx.algorithms.isomorphism.GraphMatcher(H,H).isomorphisms_iter())
        for a in range(91,amax+1):
            extra = 126+a-h-e
            if extra<0: continue
            for z in compositions(extra,6):
                w = tuple(x+y for x,y in zip(deg,z))
                if max(w)>18 or any(w[i] for i in range(6) if not deg[i]): continue
                if any(tuple(w[p[i]] for i in range(6))<w for p in autos): continue
                if any(sum(w[i] for i in U)<b for U,b in req): continue
                if any(a+18*len(U)+hs-sum(w[i] for i in U)
                       <max(floor_red(18+len(U)),floor_red(19+len(U))-18)
                       for U,hs in subs): continue
                hmask = sum(1<<k for k,p in enumerate(comb(range(6),2)) if H.has_edge(*p))
                out.append((a,hmask,w))
    print("red-maximal pivot profiles",e,len(out),out if len(out)<=30 else out[:5],flush=True)
```

