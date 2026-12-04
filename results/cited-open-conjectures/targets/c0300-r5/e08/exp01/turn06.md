```python
import os
for k in ("OPENBLAS_NUM_THREADS", "OMP_NUM_THREADS", "MKL_NUM_THREADS"):
    os.environ[k] = "1"

from fractions import Fraction as F
from functools import lru_cache
from itertools import combinations
from math import lcm
import networkx as nx
import numpy as np
from scipy.linalg import qr
from scipy.optimize import linprog
from scipy.sparse import coo_matrix
from sympy import Matrix
from sympy.polys.matrices import DomainMatrix

def bits(s):
    while s:
        b = s & -s
        yield b.bit_length()-1
        s ^= b

def build(L, moves):
    G = nx.Graph()
    for i in range(L):
        G.add_edges_from(((i,(i+1)%L),(i,L+i),(L+i,L+(i+2)%L)))
    for edges in moves:
        n = len(G)
        for j,(a,b) in enumerate(edges):
            G.remove_edge(a,b)
            G.add_edges_from(((a,n+j),(b,n+j),(n+j,n+3)))
    assert nx.check_planarity(G)[0] and not any(nx.triangles(G).values())
    assert all(G.degree(i)==3 for i in G)
    return G

def checked_minimum(G,v):
    n = len(G)
    verts = [u for u in range(n) if u!=v]
    adj = [sum(1<<j for j in G[i]) for i in range(n)]
    ports = sorted(G[v])
    free = ((1<<n)-1) ^ ((1<<v)|adj[v])
    out = [[]]
    arcs = []
    def node():
        out.append([])
        return len(out)-1
    def arc(a,b,mask,cost):
        out[a].append(len(arcs))
        arcs.append((a,b,mask,cost))
    states = {}
    for j in range(8):
        mask = sum(1<<u for k,u in enumerate(ports) if j>>k & 1)
        blocked = 0
        for u in bits(mask):
            blocked |= adj[u] & free
        if blocked not in states:
            states[blocked] = node()
        arc(0,states[blocked],mask,int(j.bit_count()>=2))
    boundary = 0
    for b in states:
        boundary |= b
    while free:
        u = min(bits(free),key=lambda i:((free & ~(1<<i) & (boundary|adj[i])).bit_count(),
                                         (adj[i]&free).bit_count(),i))
        free ^= 1<<u
        boundary = free & (boundary|adj[u])
        nxt = {}
        for blocked,i in states.items():
            B = blocked & free
            if B not in nxt:
                nxt[B] = node()
            arc(i,nxt[B],0,0)
            if not (blocked>>u & 1):
                B |= adj[u]&free
                if B not in nxt:
                    nxt[B] = node()
                arc(i,nxt[B],1<<u,0)
        states = nxt
    sink = len(out)-1
    assert states == {0:sink}
    m = len(arcs)
    er,ec,ed,ur,uc,c = [],[],[],[],[],[]
    for j,(a,b,S,cost) in enumerate(arcs):
        er.append(a); ec.append(j); ed.append(1)
        if b!=sink:
            er.append(b); ec.append(j); ed.append(-1)
        for u in bits(S):
            ur.append(u); uc.append(j)
        c.append(cost)
    E = coo_matrix((ed,(er,ec)),shape=(sink,m)).tocsr()
    A = coo_matrix((-np.ones(len(ur)),(ur,uc)),shape=(n,m)).tocsr()[verts]
    rhs = np.zeros(sink); rhs[0] = 1
    res = linprog(c,A_ub=A,b_ub=np.full(len(verts),-0.375),
                  A_eq=E,b_eq=rhs,method="highs-ds")
    assert res.success,res.message

    # Extract independent sets from positive flow, then solve on this small support.
    rem = res.x.copy()
    rows = set()
    while max(rem[j] for j in out[0])>1e-10:
        i,S,path = 0,0,[]
        while i!=sink:
            j = max(out[i],key=rem.__getitem__)
            path.append(j)
            _,i,M,_ = arcs[j]
            S |= M
        z = min(rem[j] for j in path)
        assert z>0
        rem[path] -= z
        rows.add(S)
    rows = sorted(rows)
    assert all(not S & (1<<v) and all(not(S&adj[u]) for u in bits(S)) for S in rows)
    incidence = np.array([[S>>u & 1 for S in rows] for u in verts],dtype=int)
    costs = [int((S&adj[v]).bit_count()>=2) for S in rows]
    primal = linprog(costs,A_ub=-incidence,b_ub=np.full(n-1,-0.375),
                     A_eq=np.ones((1,len(rows))),b_eq=[1],method="highs-ds")
    assert primal.success,primal.message
    ix = np.flatnonzero(primal.x>1e-10)
    tight = np.flatnonzero(abs(primal.ineqlin.residual)<1e-9)
    M = np.vstack([np.ones(len(ix),dtype=int),incidence[np.ix_(tight,ix)]])
    _,_,perm = qr(M.T.astype(float),pivoting=True,mode="economic")
    keep = perm[:len(ix)]
    K = DomainMatrix.from_Matrix(Matrix(M[keep].tolist()))
    h = DomainMatrix.from_Matrix(Matrix([8 if j==0 else 3 for j in keep]))
    num,den = K.solve_den(h)
    p = [F(int(z),8*int(den)) for z in num.to_Matrix()]
    D = lcm(*(x.denominator for x in p))
    law = [(rows[i],int(z*D)) for i,z in zip(ix,p)]
    assert all(k>0 for _,k in law) and sum(k for _,k in law)==D
    assert all(8*sum(k for S,k in law if S>>u & 1)>=3*D for u in verts)
    upper = F(sum(k for S,k in law if (S&adj[v]).bit_count()>=2),D)

    wq = [F(float(-x)).limit_denominator(10**6) for x in res.ineqlin.marginals]
    B = lcm(*(x.denominator for x in wq))
    w = dict(zip(verts,[int(B*x) for x in wq]))
    assert min(w.values())>=0

    # Independent verifier: maximum weight for each of the eight exact port traces
    # by include/exclude recursion, not via the flow LP or its shortest-path graph.
    @lru_cache(None)
    def mwis(R):
        if not R:
            return 0
        i = max(bits(R),key=lambda j:(adj[j]&R).bit_count())
        r = R^(1<<i)
        return max(mwis(r),w[i]+mwis(r&~adj[i]))
    weighted = sum(1<<u for u in verts if w[u] and u not in ports)
    H = []
    for j in range(8):
        R = weighted
        z = 0
        for i,u in enumerate(ports):
            if j>>i & 1:
                R &= ~adj[u]
                z += w[u]
        H.append(z+mwis(R))
    t = min(B*int(j.bit_count()>=2)-H[j] for j in range(8))
    lower = F(3*sum(w.values())+8*t,8*B)
    assert lower==upper
    print("delete",v,"ports",ports,"square pairs",
          [(a,b) for a,b in combinations(ports,2) if adj[a]&adj[b]&~(1<<v)],
          "exact minimum",upper,"primal denominator",D,flush=True)
    print("primal (parent-label bitmask, multiplicity):",law,flush=True)
    print("dual: scale",B,"intercept",t,"weights",{u:k for u,k in w.items() if k},
          "exact trace maxima in binary order",H,flush=True)
    if 2*upper>1:
        n1 = len(verts)
        pos = {u:i for i,u in enumerate(verts)}
        double = nx.Graph()
        double.add_nodes_from(range(2*n1))
        for a,b in G.edges:
            if v not in (a,b):
                for k in (0,n1):
                    double.add_edge(k+pos[a],k+pos[b])
        double.add_edges_from((pos[a],n1+pos[a]) for a in ports)
        assert nx.check_planarity(double)[0] and not any(nx.triangles(double).values())
        assert all(double.degree(i)==3 for i in double)
        alpha = max(H[i]+H[j] for i in range(8) for j in range(8) if not i&j)
        W = [w[u] for u in verts]*2
        assert 8*alpha < 3*sum(W)
        print("STRICT DOUBLE",sorted(double.edges()),"weights",W,
              "alpha_w",alpha,"total",sum(W),flush=True)
    return upper

for L,x,y,v in [
    (12,((0,1),(0,12),(12,14)),((0,25),(24,27),(25,27)),30),
    (16,((0,1),(0,16),(2,18)),((0,32),(32,35),(33,35)),39)
]:
    print("L",L,"first",x,"second",y,flush=True)
    checked_minimum(build(L,[x,y]),v)
```
