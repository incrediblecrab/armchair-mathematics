```python
from collections import Counter, defaultdict
from fractions import Fraction as F
from itertools import combinations
from math import lcm
from time import monotonic

import networkx as nx
import numpy as np
from pysat.solvers import Solver
from scipy.optimize import linprog

start = monotonic()
pairs = [(0, 1), (0, 2), (1, 2)]

# A region of three-terminal laws, in units of 1/8:
# each marginal is 3, no triple, each pair overlap <= 2,
# and the total mass on doubletons is <= 4.
def law(x):
    a, b, c = x
    return (a+b+c-1, 3-a-b, 3-a-c, a, 3-b-c, b, c, 0)

def det(a, b, c):
    return (a[0]*(b[1]*c[2]-b[2]*c[1])
            - a[1]*(b[0]*c[2]-b[2]*c[0])
            + a[2]*(b[0]*c[1]-b[1]*c[0]))

ineq = [((-1,0,0),0), ((0,-1,0),0), ((0,0,-1),0),
        ((1,0,0),2), ((0,1,0),2), ((0,0,1),2),
        ((1,1,0),3), ((1,0,1),3), ((0,1,1),3),
        ((-1,-1,-1),-1), ((1,1,1),4)]
extreme = set()
for rows in combinations(ineq, 3):
    cols = list(zip(*(r[0] for r in rows)))
    rhs = tuple(r[1] for r in rows)
    d = det(*cols)
    if not d:
        continue
    x = tuple(F(det(*(cols[:i]+[rhs]+cols[i+1:])), d) for i in range(3))
    if all(sum(i*j for i,j in zip(c,x)) <= b for c,b in ineq):
        h = law(x)
        assert min(h) >= 0 and sum(h) == 8
        extreme.add(h)

# Exact transportation LP feasibility by all Hall cuts. The region is
# permutation invariant, so this also covers every matching permutation.
cut_slack = []
for k in range(256):
    A = [s for s in range(8) if k >> s & 1]
    forbidden = [t for t in range(8) if all(t & s for s in A)]
    slack = (8 - max(sum(h[s] for s in A) for h in extreme)
               - max(sum(h[t] for t in forbidden) for h in extreme))
    cut_slack.append(slack)
assert min(cut_slack) >= 0
print("universal disjoint-mask coupling: vertices", len(extreme),
      "exact Hall cuts", len(cut_slack), "minimum slack", min(cut_slack), flush=True)

seeds = [nx.from_graph6_bytes(s) for s in (
    b"G]`H?c", b"OUOh?cH@?C_D_?O?_A??H", b"OUOh?cH@?C_E_?O?_@??H",
    b"OcP`_oG@GC?H?H?ES???E")] + [nx.dodecahedral_graph()]

prior_codes = """
U??OoOD@?C_H?G?C_?o_?a?C?@??@I??a_?@W???
U??OoOD@?C_H?G?C_?o_?A?C?@??@M??I_?AW???
X??OoOD@?C_H?G?C_?g_?A?C?A??@G??a_?@_??A??O_??GW??@
W??OoOD@?C_H?G?C_?o_?A?E?@@?@M??@_????C???O_??K
X??OoOD@?C_H?G?C_?g_?A?C?A??@K??G_?@???G??Cw???W??A
O??Wo_H@?C_Ao@g??@J?@
P??Wo_H@?CoGGH?C?@M??W??
Q??Wo_H@?C_A?@?Ag?c?@g?`_??
X??OoOD@?C_H?G?C_?k_?A?C?A??@M?????@???G??Ok??CG??A
V??OoOD@?C_H?G?C_?g_?Q?C?A??@G??a_?@o??@??A?
NG?Wo_H@?C_A?BoOSC?
XG?OoOD@?C_H?G?C_?o_?A?C?@C?@G??H??@???L???_?A???A@
X_?OoOD@?C_H?G?C_?o_?A?C?@@?@G??_??@??AK??GK??????B
U_?OoOD@?C_H?G?C_?g_?A?C?A@?@K??H_?????W
WG?OoOD@?C_H?G?C_?o_?A?C?@??@G??G??Bo?CC???C?@@
W_?OoOD@?C_H?G?C_?g_?A?C?A??@G??G??Bg?CA???C?@@
W_?OoOD@?C_H?G?C_?g_?A?E?A@?@G??_??H???O??@k???
XG?OoOD@?C_H?G?C_?g_?A?E?A??@M?????BG??????_??D???D
XG?OoOD@?C_H?G?C_?o_?A?C?@C?@G??G??@g??G??@G??@???Q
X_?OoOD@?C_H?G?C_?o_?A?C?@??@H??_??@G??Os??AO??A
Vg?OoOD@?C_H?G?C_?k_?I?C?A??@G??G??@???g??A_
Vg?OoOD@?C_H?G?C_?o_?A?C?@??@G??_??H_??P??@_
Ng?Ws_h@?C_A?B?@??W
Wg?OoOD@?C_H?G?C_?g_?A?C?A??@G??G_?B_??O??_??@@
Wg?OoOD@?C_H?G?C_?s_?A?C?@??@G??G??B???O??@c?@?
Og?Wo_H@?C_G_@??_CH?I
""".split()

def edits(G):
    n = len(G)
    yield G
    for v in G:
        H = G.copy()
        H.remove_node(v)
        yield H
    for u,v in G.edges:
        for k in range(3):
            H = G.copy()
            H.remove_edge(u,v)
            if k:
                nx.add_path(H,[u,*range(n,n+k),v])
            yield H
    for u,v in combinations([v for v in G if G.degree(v)==2],2):
        for k in range(6):
            if k==0 and G.has_edge(u,v):
                continue
            H=G.copy()
            nx.add_path(H,[u,*range(n,n+k),v])
            yield H

def inputs():
    for s in prior_codes:
        yield nx.from_graph6_bytes(s.encode())
    for G in seeds:
        yield from edits(G)

unrooted = defaultdict(list)
graphs = []
for G in inputs():
    G = nx.convert_node_labels_to_integers(G,ordering="sorted")
    deg = dict(G.degree())
    if min(deg.values())<2 or max(deg.values())>3 or list(deg.values()).count(2)<3:
        continue
    if not nx.is_biconnected(G) or any(nx.triangles(G).values()) or not nx.check_planarity(G)[0]:
        continue
    key=(len(G),G.number_of_edges(),nx.weisfeiler_lehman_graph_hash(G))
    if not any(nx.is_isomorphic(G,H) for H in unrooted[key]):
        unrooted[key].append(G)
        graphs.append(G)
graphs.sort(key=lambda G: -sum(d==3 for _,d in G.degree()))
print("nonisomorphic unrooted graphs",len(graphs),flush=True)

def sat83(G):
    def var(v,c):
        return 8*v+c+1
    with Solver(name="g4") as s:
        for v in G:
            for C in combinations(range(8),6):
                s.add_clause([var(v,c) for c in C])
        for u,v in G.edges:
            for c in range(8):
                s.add_clause([-var(u,c),-var(v,c)])
        u,v=next(iter(G.edges))
        for x,C in ((u,range(3)),(v,range(3,6))):
            for c in range(8):
                s.add_clause([var(x,c) if c in C else -var(x,c)])
        s.conf_budget(30000)
        if s.solve_limited() is not True:
            return False
        pos=set(i for i in s.get_model() if i>0)
        cols=[{c for c in range(8) if var(x,c) in pos} for x in range(len(G))]
        assert min(map(len,cols))>=3 and all(not cols[u]&cols[v] for u,v in G.edges)
        return True

def local_safe(G,T):
    sets,masks=[],[]
    for m in range(7):
        fixed={x for i,x in enumerate(T) if m>>i&1}
        if any(G.has_edge(u,v) for u,v in combinations(fixed,2)):
            continue
        free=set(G)-set(T)-{y for x in fixed for y in G[x]}
        comps=nx.find_cliques(nx.complement(G.subgraph(free))) if free else [()]
        for C in comps:
            sets.append(tuple(sorted(fixed|set(C))))
            masks.append(m)
    n,k=len(G),len(sets)
    inc=np.zeros((n,k),dtype=np.int8)
    for j,I in enumerate(sets):
        inc[list(I),j]=1
    interior=sorted(set(G)-set(T))
    paircols=np.array([[int(m==s) for m in masks] for s in (3,5,6)],dtype=np.int8)
    eq=np.vstack((np.ones(k),inc[list(T)]))
    ub=np.vstack((-inc[interior],paircols,paircols.sum(axis=0)))
    res=linprog(np.zeros(k),A_ub=ub,b_ub=[-3]*len(interior)+[2,2,2,4],
                A_eq=eq,b_eq=[8,3,3,3],method="highs-ds")
    if not res.success:
        assert res.status==2,res.message
        return None
    for limit in (10000,10**7):
        z=[(int(i),F(float(res.x[i])).limit_denominator(limit))
           for i in np.flatnonzero(res.x>0)]
        den=lcm(*(q.denominator for i,q in z))
        w=[(i,q.numerator*(den//q.denominator)) for i,q in z if q]
        h=[0]*8
        cover=[0]*n
        for i,k0 in w:
            I=sets[i]
            assert all(not G.has_edge(x,y) for x,y in combinations(I,2))
            assert masks[i]==sum(1<<j for j,t in enumerate(T) if t in I)
            h[masks[i]]+=k0
            for v in I:
                cover[v]+=k0
        if (min(cover)>=3*den and all(cover[t]==3*den for t in T)
            and sum(h)==8*den and max(h[s] for s in (3,5,6))<=2*den
            and h[7]==0 and sum(h[s] for s in (3,5,6))<=4*den):
            return tuple(F(y,den) for y in h),den,[(sets[i],k0) for i,k0 in w]
    return None

stats=Counter()
safe=[]
miss=[]
laws=Counter()
example=None
for G in graphs:
    if monotonic()-start>248:
        break
    stats["unrooted processed"]+=1
    if not sat83(G):
        stats["unrooted SAT uncertified"]+=1
        continue
    code=nx.to_graph6_bytes(G,header=False).strip().decode()
    autos=list(nx.algorithms.isomorphism.GraphMatcher(G,G).isomorphisms_iter())
    seen=set()
    for T in combinations(sorted(v for v in G if G.degree(v)==2),3):
        if T in seen:
            continue
        seen.update(tuple(sorted(f[v] for v in T)) for f in autos)
        H=G.copy()
        H.add_edges_from((-1,v) for v in T)
        if not nx.check_planarity(H)[0]:
            continue
        a=G.subgraph(T).number_of_edges()
        b=3+sum(d==3 for _,d in G.degree())
        cert=local_safe(G,T)
        stats[("cofacial orbits",a)]+=1
        if cert is None:
            miss.append((code,T,a,b))
            continue
        h,den,w=cert
        safe.append((b,a))
        laws[tuple(map(str,h))]+=1
        rank=(b,a,-len(w))
        if example is None or rank>example[0]:
            example=(rank,code,T,tuple(map(str,h)),den,w)
print("stats",dict(stats),"certified safe orbits",len(safe),
      "distinct labeled safe laws returned",len(laws),"unresolved safe tests",len(miss))
print("non-safe or unresolved examples (not counterexamples)",miss[:20])
print("exact safe example (rank, graph6, terminals, histogram in eighths,"
      " denominator within eighths, independent sets with numerator)",example)

hist=Counter(safe)
total=big=adj=both=0
for ix,(k,n) in enumerate(hist.items()):
    for jx,(q,m) in enumerate(hist.items()):
        if ix>jx:
            continue
        count=6*(n*m if ix<jx else n*(n+1)//2)
        total+=count
        big+=count*(k[0]+q[0]>20)
        adj+=count*bool(k[1] or q[1])
        both+=count*bool(k[1] and q[1])
print("certified joins incl. all six bijections; not isomorphism-deduplicated:",
      total,"beyond 20 branches",big,"adjacent on >=1 side",adj,
      "adjacent on both",both,"branch contributions",dict(sorted(hist.items())),
      "elapsed",round(monotonic()-start,1))
```
