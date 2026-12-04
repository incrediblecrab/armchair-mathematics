```python
from fractions import Fraction as F
from functools import cache
from math import lcm

import networkx as nx
import numpy as np
from scipy.optimize import Bounds, LinearConstraint, linprog, milp

# Extract a short, directly checkable certificate at the smallest optimum
# found in the census. Try the cube as the smaller of the two parents.
def ring(L):
    G = nx.Graph()
    for i in range(L):
        G.add_edges_from([(i,(i+1)%L),(i,L+i),(L+i,L+(i+2)%L)])
    return G

def delete(P,u,v):
    V = sorted(set(P)-{u,v})
    return nx.relabel_nodes(P.subgraph(V),dict(zip(V,range(len(V)))),copy=True),V

B,VB = delete(ring(12),0,12)
tb = tuple(VB.index(v) for v in (1,14,11,22))
assert tb == (0,12,10,20)
cube = nx.Graph((v,v^d) for v in range(8) for d in (1,2,4))
Ac,VC = delete(cube,0,1)
Ar,VR = delete(nx.from_graph6_bytes(b'Mr?GGC`EIO?`?`_O_'),5,11)

def assembly(A,ta,k):
    blocks = [(A,ta),(B,tb)]*k
    off = np.cumsum([0]+[len(H) for H,t in blocks]).tolist()
    G = nx.Graph()
    G.add_nodes_from(range(off[-1]))
    for j,(H,t) in enumerate(blocks):
        G.add_edges_from((off[j]+u,off[j]+v) for u,v in H.edges)
        h = (j+1)%len(blocks)
        G.add_edges_from((off[j]+t[2+i],off[h]+blocks[h][1][i]) for i in (0,1))
    assert nx.is_connected(G) and all(v==3 for _,v in G.degree)
    assert not any(nx.triangles(G).values()) and nx.check_planarity(G)[0]
    return G

def alpha_by_branching(H):
    vs = sorted(H)
    adj = [sum(1<<vs.index(v) for v in H[u]) for u in vs]
    @cache
    def mw(S):
        if not S: return 0
        v = max((i for i in range(len(vs)) if S>>i&1),
                key=lambda i:(S&adj[i]).bit_count())
        R = S^(1<<v)
        return max(mw(R),1+mw(R&~adj[v]))
    return mw((1<<len(vs))-1)

def transfer(H,t,W):
    # Enumerate independent subsets with deletion recursion. Record exact
    # right state and require freedom from the preceding right state.
    adj = [sum(1<<v for v in H[u]) for u in range(len(H))]
    T = [[None]*4 for _ in range(4)]
    def visit(S,m,val):
        if not S:
            a,b,c,d = [(m>>v)&1 for v in t]
            L,R = a+2*b,c+2*d
            for p in range(4):
                if not p&L and (T[p][R] is None or val>T[p][R]):
                    T[p][R] = val
            return
        bit = S&-S
        v = bit.bit_length()-1
        visit(S^bit,m,val)
        visit((S^bit)&~adj[v],m|bit,val+W[v])
    visit((1<<len(H))-1,0,0)
    return T

def product(P,Q):
    def entry(i,j):
        return max((P[i][t]+Q[t][j] for t in range(4)
                    if P[i][t] is not None and Q[t][j] is not None),default=None)
    return [[entry(i,j) for j in range(4)] for i in range(4)]

for name,A,ta,labels in [
        ("cube",Ac,tuple(VC.index(v) for v in (2,3,4,5)),VC),
        ("census minimum",Ar,(4,9,5,10),VR)]:
    w = [int(i in ta) for i in range(len(A))]+[1]*len(B)
    J = assembly(A,ta,1)
    support = [v for v in J if w[v]]
    comps = [J.subgraph(C) for C in nx.connected_components(J.subgraph(support))]
    vals = [(len(C),alpha_by_branching(C)) for C in comps]
    rows = [tuple(sorted(s)) for s in nx.find_cliques(nx.complement(J))]
    z = max(sum(w[v] for v in s) for s in rows)
    assert z == sum(a for n,a in vals)
    print(name,"base support components (order,alpha)",vals,
          "base maximum/total",F(z,sum(w)),flush=True)
    if F(z,sum(w)) != F(5,13): continue
    tight = sorted(s for s in rows if sum(w[v] for v in s)==z)
    M = np.array([[int(v in s) for s in tight] for v in range(len(J))],dtype=np.int32)
    R = len(tight)
    eq = np.ones((1,R))
    # Thirteen equally likely rows, if possible. Integrality is only a
    # convenience; a rational distribution suffices and is checked below.
    ip = milp(np.zeros(R),integrality=np.ones(R),bounds=Bounds(0,13),
              constraints=[LinearConstraint(eq,13,13),LinearConstraint(M,5,np.inf)],
              options={'time_limit':30})
    if ip.x is not None:
        y = [int(round(a)) for a in ip.x]
    else:
        lp = linprog(np.zeros(R),A_eq=eq,b_eq=[1],A_ub=-M,b_ub=[-5/13]*len(J),
                     method='highs-ds')
        if not lp.success:
            print("no period-one witness for this template",flush=True)
            continue
        r = [F(float(a)).limit_denominator(10**7) for a in lp.x]
        den = lcm(*(a.denominator for a in r))
        y = [int(a*den) for a in r]
    D = sum(y)
    assert min(y)>=0 and D>0
    selected = [s for c,s in zip(y,tight) for _ in range(c)] if D<=1000 else None
    cover = [sum(c for c,s in zip(y,tight) if v in s) for v in J]
    assert all(13*v>=5*D for v in cover)
    T = product(transfer(A,ta,w[:len(A)]),transfer(B,tb,w[len(A):]))
    power = [[0 if i==j else None for j in range(4)] for i in range(4)]
    maxima = {}
    for k in range(1,8):
        power = product(power,T)
        if k not in (1,3,5,7): continue
        G = assembly(A,ta,k)
        full = w*k
        Cs = [G.subgraph(S) for S in nx.connected_components(
            G.subgraph([v for v in G if full[v]]))]
        branch = sum(alpha_by_branching(C) for C in Cs)
        dp = max(power[i][i] for i in range(4) if power[i][i] is not None)
        assert dp==branch and F(dp,sum(full))==F(5,13)
        maxima[k] = (dp,sum(full),[len(C) for C in Cs])
    print("base labels A then B:",labels,VB,"original ports:",
          [labels[i] for i in ta],[VB[i] for i in tb])
    print("total rows:",D,"motif transfer:",T,"closed (alpha_w,total,component orders):",maxima)
    if selected is not None and D<=32:
        masks = [sum(1<<i for i,s in enumerate(selected) if v in s) for v in J]
        # Thin surplus incidences, preserving independence.
        for v in J:
            while masks[v].bit_count()*13>5*D:
                masks[v] &= masks[v]-1
        assert all(m.bit_count()*13==5*D for m in masks)
        assert all(not(masks[a]&masks[b]) for a,b in J.edges)
        print("explicit vertex color masks A then B:",masks[:len(A)],masks[len(A):])
    else:
        print("explicit (multiplicity,base vertex mask):",
              [(c,sum(1<<v for v in s)) for c,s in zip(y,tight) if c])
    break
else:
    raise RuntimeError("no compact sharp example recovered")
```
