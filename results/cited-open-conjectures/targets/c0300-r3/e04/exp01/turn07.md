```python
from collections import Counter, defaultdict
from fractions import Fraction as Q
from itertools import combinations
from math import lcm
from time import monotonic
import networkx as nx
import numpy as np
from pysat.solvers import Solver
from scipy.optimize import linprog

# Determine which small subgraphs actually explain the exact endpoint
# restrictions. The six-vertex theta has three r-s paths of lengths 2,2,3.
# Its independent sets satisfy |I| <= 2 + 1_{p,q in I}, where p,q are
# the middles of the short paths. Thus 8t_pq >= 2. For any neighbor z
# of q, disjointness gives 8t_pz <= 1. Test whether more is needed.
start = monotonic()

def adj(G):
    return [sum(1 << u for u in G[v]) for v in range(len(G))]

def signature(G):
    A = adj(G)
    deg = [sum(1<<v for v in G if G.degree(v)==d) for d in range(4)]
    sig = []
    for v in G:
        f = seen = 1<<v
        row = []
        while f:
            row.append(sum((f&D).bit_count()<<(4*i) for i,D in enumerate(deg)))
            reach = 0
            while f:
                k = f & -f
                reach |= A[k.bit_length()-1]
                f ^= k
            f = reach & ~seen
            seen |= f
        sig.append(tuple(row))
    return tuple(sorted(sig))

def grow(level):
    out = defaultdict(list)
    for G in level:
        n = len(G)
        free = [v for v in G if G.degree(v)<3]
        leaves = {v for v in free if G.degree(v)==1}
        for d in (1,2,3):
            if d>1 and len(leaves)>d:
                continue
            for T in combinations(free,d):
                if d>1 and (not leaves.issubset(T) or
                            any(G.has_edge(a,b) for a,b in combinations(T,2))):
                    continue
                H = G.copy()
                H.add_edges_from((n,v) for v in T)
                if d==3:
                    low = {v for v in H if H.degree(v)<3}
                    if low and not low.issubset(nx.articulation_points(H)):
                        continue
                bucket = out[signature(H)]
                if any(nx.is_isomorphic(H,K) for K in bucket):
                    continue
                if d==1 or nx.check_planarity(H)[0]:
                    bucket.append(H)
    return [G for b in out.values() for G in b]

def pairs(G):
    rest = {(a,b) for a,b in combinations(sorted(v for v in G if G.degree(v)<3),2)
            if not G.has_edge(a,b)}
    if rest:
        aut = list(nx.algorithms.isomorphism.GraphMatcher(G,G).isomorphisms_iter())
        while rest:
            x,y = min(rest)
            rest -= {tuple(sorted((p[x],p[y]))) for p in aut}
            G.add_edge(x,y)
            ok = nx.check_planarity(G)[0]
            G.remove_edge(x,y)
            if ok:
                yield x,y

def bounds(G,A):
    n = len(G)
    L = np.zeros((n,n),dtype=int)
    U = np.full((n,n),3,dtype=int)
    theta = []
    for p,q in combinations(range(n),2):
        N = A[p]&A[q]
        if G.has_edge(p,q):
            U[p,q] = U[q,p] = 0
            continue
        if N:
            L[p,q] = L[q,p] = 1
        if any(A[z]&A[q] for z in G[p]):
            U[p,q] = U[q,p] = 2
        if N.bit_count()<2:
            continue
        for r,s in combinations((v for v in G[p] if N>>v&1),2):
            C = set(G[r])-{p,q}
            D = set(G[s])-{p,q}
            if any(G.has_edge(c,d) for c in C for d in D):
                theta.append((p,q))
                break
    np.fill_diagonal(L,3)
    for p,q in theta:
        L[p,q] = L[q,p] = 2
        for a,b in ((p,q),(q,p)):
            for z in G[b]:
                U[a,z] = U[z,a] = min(1,U[a,z])
    return L,U

def closure(L,U):
    # Three marginal events, each of mass 3 in a space of total mass 8.
    L,U = L.copy(),U.copy()
    while True:
        orig = L.copy(),U.copy()
        for v in range(len(L)):
            a,b = L[:,v].copy(),U[:,v].copy()
            L = np.maximum(L,np.maximum(a[:,None]+a[None,:]-3,1-b[:,None]-b[None,:]))
            U = np.minimum(U,3-np.maximum(a[:,None]-b[None,:],a[None,:]-b[:,None]))
        if np.array_equal(L,orig[0]) and np.array_equal(U,orig[1]):
            return L,U
        assert np.all(L<=U)

def columns(G):
    sets = [0]
    for v,N in enumerate(adj(G)):
        sets += [s|(1<<v) for s in sets if not s&N]
    A = ((np.array(sets)[None,:]>>np.arange(len(G))[:,None])&1)
    return sets,np.vstack([np.ones(len(sets),dtype=int),A])

def rat(z):
    return np.array([Q(float(i)).limit_denominator(10**7) for i in z],dtype=object)

def exact(x,y,data):
    sets,A = data
    b = [8]+[3]*(len(A)-1)
    c = A[x+1]*A[y+1]
    result = []
    for sign in (1,-1):
        r = linprog(sign*c,A_eq=A,b_eq=b,method='highs-ds')
        if r.status==2:
            return None
        assert r.success,r.message
        J = np.flatnonzero(r.x>0)
        p,d = rat(r.x[J]),rat(r.eqlin.marginals)
        v = c[J]@p
        assert min(p)>=0 and all(A[:,J]@p==b)
        assert all(d@A<=sign*c) and sign*v==d@b
        den = lcm(*(k.denominator for k in p))
        result.append((v,(8*den,[(sets[j],int(k*den)) for j,k in zip(J,p)]),
                       tuple(map(str,d))))
    return result

def obstruction(G,x,y,k):
    H = G.copy()
    if k:
        nx.add_path(H,[x,*range(len(H),len(H)+k-1),y])
    assert nx.check_planarity(H)[0] and max(dict(H.degree()).values())<=3
    assert not any(nx.triangles(H).values())
    sets,A = columns(H)
    A = A[1:]
    r = linprog(-np.ones(len(H)),A_ub=A.T,b_ub=np.ones(len(sets)),method='highs-ds')
    assert r.success
    z = rat(r.x)
    d = lcm(*(k.denominator for k in z))
    w = [int(k*d) for k in z]
    alpha = max(np.array(w,dtype=object)@A)
    assert min(w)>=0 and 8*alpha<3*sum(w)
    print("STRICT",x,y,k,sorted(H.edges()),w,sum(w),alpha,3*sum(w)-8*alpha,flush=True)
    raise SystemExit

def var(v,i):
    return 8*v+1+i

def fix(v,C):
    return [var(v,i) if i in C else -var(v,i) for i in range(8)]

def sat(s,G,x,y,k):
    if not s.solve(assumptions=fix(x,{0,1,2})+fix(y,set(range(k))|set(range(3,6-k)))):
        return False
    model = {i for i in s.get_model() if i>0}
    C = [sum(1<<i for i in range(8) if var(v,i) in model) for v in range(len(G))]
    assert min(c.bit_count() for c in C)>=3 and not any(C[a]&C[b] for a,b in G.edges)
    assert C[x].bit_count()==C[y].bit_count()==3 and (C[x]&C[y]).bit_count()==k
    return True

level = [nx.empty_graph(1)]
seen = set()
allcount = Counter()
for n in range(2,14):
    level = grow(level)
    count = Counter()
    for j,G in enumerate(level,1):
        M = list(pairs(G))
        if not M:
            continue
        A = adj(G)
        L,U = bounds(G,A)
        closed = data = None
        clauses = [[var(v,i) for i in T] for v in G for T in combinations(range(8),6)]
        clauses += [[-var(a,i),-var(b,i)] for a,b in G.edges for i in range(8)]
        with Solver(name='g4',bootstrap_with=clauses) as s:
            for x,y in M:
                l,u = int(L[x,y]),int(U[x,y])
                count["marked"] += 1
                if l==2 or u==1:
                    count["theta boundary"] += 1
                if sat(s,G,x,y,l) and sat(s,G,x,y,u):
                    continue
                if closed is None:
                    closed = closure(L,U)
                a,b = (int(mat[x,y]) for mat in closed)
                if (l,u)!=(a,b) and sat(s,G,x,y,a) and sat(s,G,x,y,b):
                    count["also needs propagation"] += 1
                    continue
                if data is None:
                    data = columns(G)
                res = exact(x,y,data)
                if res is None:
                    obstruction(G,x,y,0)
                v,w = res[0][0],res[1][0]
                if v>2 or w<1:
                    obstruction(G,x,y,3 if v>2 else 2)
                key = (l,u,a,b,str(v),str(w))
                count["LP "+str(key)] += 1
                if key not in seen:
                    seen.add(key)
                    print("unexplained or nonintegral-coloring endpoint",key,
                          "edges",sorted(G.edges()),"x,y",x,y,
                          "exact endpoints with primal and dual certificates",res,flush=True)
        if monotonic()-start>258:
            break
    allcount.update(count)
    print("order",n,"graphs processed",j,"/",len(level),"results",dict(count),
          "elapsed",round(monotonic()-start,1),flush=True)
    if j<len(level) or monotonic()-start>155:
        break
print("aggregate",dict(allcount))
```
