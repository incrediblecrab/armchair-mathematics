```python
import os
for k in ("OPENBLAS_NUM_THREADS", "OMP_NUM_THREADS", "MKL_NUM_THREADS"):
    os.environ[k] = "1"

import time
from collections import Counter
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

start = time.monotonic()

def ring(L):
    G = nx.Graph()
    for i in range(L):
        G.add_edges_from([(i,(i+1)%L),(i,L+i),(L+i,L+(i+2)%L)])
    return G

def canon(G):
    ok, emb = nx.check_planarity(G)
    assert ok
    n = len(G)
    rot = [tuple(emb.neighbors_cw_order(i)) for i in range(n)]
    seen = set()
    faces = [emb.traverse_face(i,j,seen) for i in range(n) for j in rot[i]
             if (i,j) not in seen]
    sig = [[] for _ in range(n)]
    for f in faces:
        for i in f:
            sig[i].append(len(f))
    def colors(seq):
        ids = {x:i for i,x in enumerate(sorted(set(seq)))}
        return [ids[x] for x in seq]
    col = colors([tuple(sorted(t)) for t in sig])
    while True:
        new = colors([(col[i],tuple(sorted(col[j] for j in rot[i]))) for i in range(n)])
        if new == col:
            break
        col = new
    counts = Counter(col)
    rare = min(counts,key=lambda x:(counts[x],x))
    best, orders = None, []
    for r in range(n):
        if col[r] != rare:
            continue
        for first in rot[r]:
            for s in (-1,1):
                order, lab, pre, code = [r], [-1]*n, [-1]*n, bytearray()
                lab[r],pre[r] = 0,first
                for a in order:
                    ns = rot[a]
                    k = ns.index(pre[a])
                    for j in (k,(k+s)%3,(k-s)%3):
                        b = ns[j]
                        if lab[b]<0:
                            lab[b],pre[b] = len(order),a
                            order.append(b)
                        code.append(lab[b])
                key = bytes(code)
                if best is None or key<best:
                    best,orders = key,[order]
                elif key==best:
                    orders.append(order)
    inv = [orders[0].index(i) for i in range(n)]
    return best,[tuple(o[j] for j in inv) for o in orders],faces

def edge(a,b):
    return (a,b) if a<b else (b,a)

def children(G,aut,faces,k):
    pool = set()
    for f in faces:
        E = [edge(f[i-1],f[i]) for i in range(len(f))]
        pool.update(tuple(sorted(x)) for x in combinations(E,k))
    while pool:
        x = min(pool)
        pool.difference_update(tuple(sorted(edge(p[a],p[b]) for a,b in x)) for p in aut)
        n,H = len(G),G.copy()
        for j,(a,b) in enumerate(x):
            H.remove_edge(a,b)
            H.add_edges_from([(a,n+j),(b,n+j)])
        if k==2:
            H.add_edge(n,n+1)
        else:
            H.add_edges_from((n+3,n+j) for j in range(3))
        yield x,H

def bits(s):
    while s:
        b = s & -s
        yield b.bit_length()-1
        s -= b

def network(G,v):
    # A unit flow is exactly a distribution on paths, one per independent set.
    n = len(G)
    ports = sum(1<<j for j in G[v])
    adj = [sum(1<<j for j in G[i]) & ~(1<<v) for i in range(n)]
    free = ((1<<n)-1) & ~((1<<v)|ports)
    out = [[]]
    tail,head,mask,cost = [],[],[],[]
    def node():
        out.append([])
        return len(out)-1
    def arc(a,b,S,c):
        out[a].append(len(tail))
        tail.append(a); head.append(b); mask.append(S); cost.append(c)
    states = {}
    for j in range(8):
        S = sum(1<<u for k,u in enumerate(sorted(G[v])) if j>>k & 1)
        blocked = 0
        for u in bits(S):
            blocked |= adj[u] & free
        if blocked not in states:
            states[blocked] = node()
        arc(0,states[blocked],S,int(j.bit_count()>=2))
    boundary = 0
    for b in states:
        boundary |= b
    while free:
        def score(u):
            b = 1<<u
            return ((free & ~b & (boundary|adj[u])).bit_count(),
                    (adj[u]&free).bit_count(), u)
        u = min(bits(free),key=score)
        b = 1<<u
        free ^= b
        boundary = free & (boundary|adj[u])
        nxt = {}
        for blocked,i in states.items():
            B = blocked & free
            if B not in nxt:
                nxt[B] = node()
            arc(i,nxt[B],0,0)
            if not blocked&b:
                B |= adj[u]&free
                if B not in nxt:
                    nxt[B] = node()
                arc(i,nxt[B],b,0)
        states = nxt
    sink = len(out)-1
    assert states=={0:sink}
    return adj,tail,head,mask,cost,out

def primal_weights(rows, approx, verts, costs):
    A = np.array([[S>>u & 1 for S in rows] for u in verts],dtype=int)
    def good(p):
        return min(p)>=0 and sum(p)==1 and all(
            8*sum(h for h,z in zip(p,a) if z)>=3 for a in A)
    p = [F(float(x)).limit_denominator(10**6) for x in approx]
    if good(p):
        return p
    # Recover the exact basic solution of a small LP on the extracted paths.
    res = linprog(costs,A_ub=-A,b_ub=np.full(len(A),-0.375),
                  A_eq=np.ones((1,len(rows))),b_eq=[1],method="highs-ds")
    assert res.success,res.message
    ix = np.flatnonzero(res.x>1e-10)
    tight = np.flatnonzero(abs(res.ineqlin.residual)<1e-9)
    E = np.vstack([np.ones(len(ix),dtype=int),A[np.ix_(tight,ix)]])
    _,_,perm = qr(E.T.astype(float),pivoting=True,mode="economic")
    keep = perm[:len(ix)]
    K = DomainMatrix.from_Matrix(Matrix(E[keep].tolist()))
    h = DomainMatrix.from_Matrix(Matrix([8 if j==0 else 3 for j in keep]))
    num,den = K.solve_den(h)
    p = [F(0)]*len(rows)
    for i,z in zip(ix,num.to_Matrix()):
        p[i] = F(int(z),8*int(den))
    assert good(p)
    return p

def solve(G,v):
    adj,T,H,S,C,out = network(G,v)
    sink = len(out)-1
    N,m = len(G),len(T)
    verts = [i for i in range(N) if i!=v]
    rr,cc,dd,vr,vc = [],[],[],[],[]
    for j,(a,b,sm) in enumerate(zip(T,H,S)):
        rr.append(a); cc.append(j); dd.append(1)
        if b!=sink:
            rr.append(b); cc.append(j); dd.append(-1)
        for u in bits(sm):
            vr.append(u); vc.append(j)
    Aeq = coo_matrix((dd,(rr,cc)),shape=(sink,m)).tocsr()
    A = coo_matrix((-np.ones(len(vr)),(vr,vc)),shape=(N,m)).tocsr()[verts]
    rhs = np.zeros(sink); rhs[0] = 1
    res = linprog(C,A_ub=A,b_ub=np.full(len(verts),-0.375),
                  A_eq=Aeq,b_eq=rhs,method="highs-ds")
    assert res.success,res.message
    rem = res.x.copy()
    rows,approx = [],[]
    while max(rem[j] for j in out[0])>1e-10:
        i,sm,path = 0,0,[]
        while i!=sink:
            j = max(out[i],key=rem.__getitem__)
            path.append(j)
            sm |= S[j]
            i = H[j]
        h = min(rem[j] for j in path)
        assert h>0
        rem[path] -= h
        assert not any(adj[u]&sm for u in bits(sm))
        rows.append(sm); approx.append(h)
    ports = sum(1<<u for u in G[v])
    c = [int((s&ports).bit_count()>=2) for s in rows]
    p = primal_weights(rows,approx,verts,c)
    ub = sum(x*y for x,y in zip(p,c))

    y = [F(float(-x)).limit_denominator(10**6) for x in res.ineqlin.marginals]
    B = lcm(*(x.denominator for x in y))
    w = [0]*N
    for u,x in zip(verts,y):
        w[u] = int(x*B)
    assert min(w)>=0
    # Exact shortest path checks every dual inequality, including nonmaximal sets.
    d = [0]*(sink+1)
    for i in reversed(range(sink)):
        d[i] = min(B*C[j]-sum(w[u] for u in bits(S[j]))+d[H[j]] for j in out[i])
    lb = F(3*sum(w)+8*d[0],8*B)
    assert lb==ub,(lb,ub)
    if lb>F(1,2):
        patch = G.copy(); patch.remove_node(v)
        nodes = sorted(patch)
        lab = {u:i for i,u in enumerate(nodes)}
        n = len(nodes)
        H2 = nx.Graph()
        H2.add_nodes_from(range(2*n))
        for a,b in patch.edges:
            for k in (0,n):
                H2.add_edge(k+lab[a],k+lab[b])
        H2.add_edges_from((lab[u],n+lab[u]) for u in G[v])
        assert nx.check_planarity(H2)[0] and not any(nx.triangles(H2).values())
        assert all(H2.degree(i)==3 for i in H2)
        W = [w[u] for u in nodes]*2
        neighbors = [sum(1<<j for j in H2[i]) for i in H2]
        @lru_cache(None)
        def mwis(s):
            if not s:
                return 0
            i = max(bits(s),key=lambda j:(neighbors[j]&s).bit_count())
            r = s^(1<<i)
            return max(mwis(r), W[i]+mwis(r&~neighbors[i]))
        alpha = mwis(sum(1<<i for i,x in enumerate(W) if x))
        assert 8*alpha < 3*sum(W)
        print("STRICT",sorted(H2.edges()),W,alpha,sum(W),flush=True)
        raise SystemExit
    return lb

roots = {}
for L in (8,12,16):
    G = ring(L)
    k,aut,faces = canon(G)
    roots[k] = (f"R{L}",G,aut,faces)
    print("ring",L,[(v,str(solve(G,v))) for v in sorted(G)
                    if v==min(p[v] for p in aut)],flush=True)

G = nx.complete_graph(4)
key,aut,faces = canon(G)
gen = [(G,aut,faces)]
parents = {}
for n in range(6,17,2):
    nxt = {}
    for G,aut,faces in gen:
        for x,H in children(G,aut,faces,2):
            k,a,f = canon(H)
            if k in nxt:
                continue
            nxt[k] = H,a,f
            if min(map(len,f))>=4 and not any(nx.triangles(H).values()):
                parents[k] = (f"P{n}:{k.hex()}",H,a,f)
    gen = list(nxt.values())
    print("order",n,"polyhedra",len(gen),"cumulative triangle-free",len(parents),flush=True)
parents.update(roots)
assert len(parents)==23
first = {}
moves = 0
for name,G,aut,faces in roots.values():
    for x,H in children(G,aut,faces,3):
        moves += 1
        k,a,f = canon(H)
        first.setdefault(k,(f"{name}/{x}",H,a,f))
print("first tripod move orbits",moves,"distinct children",len(first),flush=True)

for title,batch in (("parents",parents),("one tripod",first)):
    total = Counter()
    best = None
    for name,G,aut,f in batch.values():
        sub = Counter()
        for v in sorted(G):
            if v!=min(p[v] for p in aut):
                continue
            val = solve(G,v)
            sub[val] += 1
            if best is None or val>best[0]:
                best = (val,name,v)
        total.update(sub)
        if title=="one tripod":
            print(name,"orbits",sum(sub.values()),"maximum",max(sub),flush=True)
    print(title,"exact optimum:orbit count",[(str(k),total[k]) for k in sorted(total)],
          "worst",best,"elapsed",round(time.monotonic()-start,1),flush=True)
```
