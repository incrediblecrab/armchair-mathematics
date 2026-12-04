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

# Include pieces with additional spare degree slots. In particular, check
# both equality thresholds and whether any marked pair forces a single t.
start = monotonic()

def signature(G):
    n = len(G)
    adj = [sum(1 << u for u in G[v]) for v in range(n)]
    degm = [sum(1 << v for v in G if G.degree(v)==d) for d in range(4)]
    sig = []
    for v in range(n):
        seen = front = 1 << v
        row = []
        while front:
            row.append(sum((front & M).bit_count() << (4*d) for d,M in enumerate(degm)))
            nxt = 0
            while front:
                b = front & -front
                nxt |= adj[b.bit_length()-1]
                front ^= b
            front = nxt & ~seen
            seen |= front
        sig.append(tuple(row))
    return tuple(sorted(sig))

def grow(level):
    buckets = defaultdict(list)
    for H in level:
        n = len(H)
        free = [v for v in H if H.degree(v)<3]
        leaves = {v for v in H if H.degree(v)==1}
        for d in (1,2,3):
            if d>1 and len(leaves)>d:
                continue
            for T in combinations(free,d):
                if d>1 and (not leaves.issubset(T) or
                            any(H.has_edge(a,b) for a,b in combinations(T,2))):
                    continue
                G = H.copy()
                G.add_edges_from((n,v) for v in T)
                # In each connected graph choose a noncut vertex of minimum
                # degree among noncut vertices. Its deletion is a parent.
                if d==3:
                    low = {v for v in G if G.degree(v)<3}
                    if low and not low.issubset(nx.articulation_points(G)):
                        continue
                bucket = buckets[signature(G)]
                if any(nx.is_isomorphic(G,F) for F in bucket):
                    continue
                if d>1 and not nx.check_planarity(G)[0]:
                    continue
                bucket.append(G)
    return [G for b in buckets.values() for G in b]

def pairs(G):
    rest = {(x,y) for x,y in combinations(sorted(v for v in G if G.degree(v)<=2),2)
            if not G.has_edge(x,y)}
    if not rest:
        return
    perms = list(nx.algorithms.isomorphism.GraphMatcher(G,G).isomorphisms_iter())
    while rest:
        x,y = min(rest)
        rest -= {tuple(sorted((p[x],p[y]))) for p in perms}
        G.add_edge(x,y)
        planar = nx.check_planarity(G)[0]
        G.remove_edge(x,y)
        if planar:
            yield x,y

def columns(G):
    masks = [0]
    for v in range(len(G)):
        N = sum(1 << a for a in G[v])
        masks += [s | (1 << v) for s in masks if not s & N]
    A = ((np.array(masks)[None,:] >> np.arange(len(G))[:,None]) & 1)
    return masks,np.vstack([np.ones(len(masks),dtype=int),A])

def rational(a):
    return np.array([Q(float(v)).limit_denominator(10**7) for v in a],dtype=object)

def obstruction(G,x,y,k):
    H = G.copy()
    if k:
        nx.add_path(H,[x,*range(len(H),len(H)+k-1),y])
    assert nx.check_planarity(H)[0] and max(dict(H.degree()).values())<=3
    assert not any(nx.triangles(H).values())
    masks,A = columns(H)
    r = linprog(-np.ones(len(H)),A_ub=A[1:].T,b_ub=np.ones(len(masks)),method='highs-ds')
    assert r.success,r.message
    z = rational(r.x)
    d = lcm(*(v.denominator for v in z))
    w = [int(a*d) for a in z]
    scores = w @ A[1:].astype(object)
    alpha = int(max(scores))
    assert min(w)>=0 and 8*alpha<3*sum(w)
    print("STRICT",x,y,k,sorted(H.edges()),w,"w(V)",sum(w),"alpha_w",alpha,
          "maximizer",masks[np.argmax(scores)],"gap",3*sum(w)-8*alpha,flush=True)
    raise SystemExit

def lp(G,x,y,data):
    masks,A = data
    b = [8]+[3]*len(G)
    c = A[x+1]*A[y+1]
    result = []
    for sign in (1,-1):
        r = linprog(sign*c,A_eq=A,b_eq=b,method='highs-ds')
        if r.status==2:
            obstruction(G,x,y,0)
        assert r.success,r.message
        J = np.flatnonzero(r.x>0)
        p,dual = rational(r.x[J]),rational(r.eqlin.marginals)
        val = c[J]@p
        assert min(p)>=0 and all(A[:,J]@p==b)
        assert all(dual@A<=sign*c) and sign*val==dual@b
        den = lcm(*(v.denominator for v in p))
        result.append((val,(8*den,[(masks[j],int(v*den)) for j,v in zip(J,p)]),
                       list(map(str,dual))))
    return result

var = lambda v,i: 1+8*v+i
def fix(v,colors):
    return [var(v,i) if i in colors else -var(v,i) for i in range(8)]
def sat(solver,G,x,y,k):
    assumptions = fix(x,{0,1,2})+fix(y,set(range(k))|set(range(3,6-k)))
    if not solver.solve(assumptions=assumptions):
        return False
    pos = set(v for v in solver.get_model() if v>0)
    colors = [sum(1<<i for i in range(8) if var(v,i) in pos) for v in range(len(G))]
    assert all(c.bit_count()>=3 for c in colors)
    assert all(not colors[a]&colors[b] for a,b in G.edges)
    assert colors[x].bit_count()==colors[y].bit_count()==3
    assert (colors[x]&colors[y]).bit_count()==k
    return True

level = [nx.empty_graph(1)]
interesting = set()
for n in range(2,14):
    level = grow(level)
    hist = Counter()
    fallback = 0
    done = 0
    for G in level:
        marked = list(pairs(G))
        if marked:
            clauses = [[var(v,i) for i in T] for v in G for T in combinations(range(8),6)]
            clauses += [[-var(a,i),-var(b,i)] for a,b in G.edges for i in range(8)]
            data = None
            with Solver(name='g4',bootstrap_with=clauses) as solver:
                for x,y in marked:
                    lo = int(bool(set(G[x]) & set(G[y])))
                    hi = 2 if any(G.has_edge(a,b) for a in G[x] for b in G[y]) else 3
                    if sat(solver,G,x,y,lo) and sat(solver,G,x,y,hi):
                        L,U = lo,hi
                    else:
                        fallback += 1
                        if data is None:
                            data = columns(G)
                        sol = lp(G,x,y,data)
                        L,U = (s[0] for s in sol)
                        if U<1 or L>2:
                            obstruction(G,x,y,2 if U<1 else 3)
                        if (U<=1 or L>=2 or L==U) and (L,U) not in interesting:
                            interesting.add((L,U))
                            print("first boundary profile",str(L),str(U),"n",n,"edges",
                                  sorted(G.edges()),"x,y",x,y,
                                  "(8t, probability denominator and mask masses, scaled LP dual)",
                                  [(str(t),p,z) for t,p,z in sol],flush=True)
                    hist[L,U] += 1
        done += 1
        if monotonic()-start>255:
            break
    print("order",n,"unmarked graphs processed",done,"/",len(level),
          "cofacial marked classes",sum(hist.values()),"LP fallbacks",fallback,
          "exact (8L,8U):count",sorted((str(l),str(u),k) for (l,u),k in hist.items()),
          "elapsed",round(monotonic()-start,1),flush=True)
    if done<len(level) or monotonic()-start>145:
        break
```
