```python
from collections import Counter, defaultdict
from fractions import Fraction as Q
from itertools import combinations_with_replacement
from math import lcm
from time import monotonic
import networkx as nx
import numpy as np
from scipy.optimize import linprog

start = monotonic()
def edge(a, b):
    return (a, b) if a <= b else (b, a)

def make_graph(n, F):
    G = nx.Graph()
    G.add_nodes_from(range(n))
    for (a,b), m in Counter(edge(a,b) for a,b in F).items():
        G.add_edge(a,b,m=m)
    return G

def types(G):
    return sorted(edge(a,b) for a,b in G.edges())

def same_m(a,b):
    return a["m"] == b["m"]

def signature(G):
    adj = [sum(1 << u for u in G[v]) for v in G]
    rows = []
    for v in G:
        f = seen = 1 << v
        shells = []
        while f:
            shells.append(f.bit_count())
            reach = 0
            while f:
                k = f & -f
                reach |= adj[k.bit_length()-1]
                f ^= k
            f = reach & ~seen
            seen |= f
        rows.append((tuple(shells), G.has_edge(v,v),
                     tuple(sorted(d["m"] for _,_,d in G.edges(v,data=True)))))
    return tuple(sorted(rows))

def actions(G):
    if "actions" not in G.graph:
        E = types(G)
        ind = {e:i for i,e in enumerate(E)}
        gm = nx.algorithms.isomorphism.GraphMatcher(G,G,edge_match=same_m)
        G.graph["actions"] = list({tuple(ind[edge(p[a],p[b])] for a,b in E)
                                   for p in gm.isomorphisms_iter()})
    return G.graph["actions"]

def pair_reps(G, candidates):
    rest = set(candidates)
    if not rest:
        return
    perms = actions(G)
    while rest:
        i,j = min(rest)
        yield i,j
        rest.difference_update(edge(p[i],p[j]) for p in perms)

def grow(parents):
    n = len(parents[0])
    buckets = defaultdict(list)
    def put(F, need_planarity):
        defects = sum(a == b for a,b in F) + len(F)-len(set(F))
        if defects > 2:
            return
        G = make_graph(n+2,F)
        bucket = buckets[signature(G)]
        if any(nx.is_isomorphic(G,K,edge_match=same_m) for K in bucket):
            return
        if not need_planarity or nx.check_planarity(G)[0]:
            bucket.append(G)

    for G in parents:
        E = types(G)
        F = [e for e in E for _ in range(G.edges[e]["m"])]
        perms = actions(G)
        for i,(a,b) in enumerate(E):
            if any(p[i] < i for p in perms):
                continue
            R = F.copy()
            R.remove((a,b))
            put(R + [(a,n),(b,n),(n,n+1),(n+1,n+1)], False)
            put(R + [(a,n),(n,n+1),(n,n+1),(b,n+1)], False)
        if any(a == b for a,b in E):
            continue
        cand = []
        for i,j in combinations_with_replacement(range(len(E)),2):
            if i == j and G.edges[E[i]]["m"] < 2:
                continue
            if all(G.edges[e]["m"]-(k==i)-(k==j) <= 1 for k,e in enumerate(E)):
                cand.append((i,j))
        for i,j in pair_reps(G,cand):
            (a,b),(c,d) = E[i],E[j]
            R = F.copy()
            R.remove(E[i]); R.remove(E[j])
            put(R + [(a,n),(b,n),(c,n+1),(d,n+1),(n,n+1)], True)
    return [G for bucket in buckets.values() for G in bucket]

def marked_pieces(G):
    n = len(G)
    E = types(G)
    F = [e for e in E for _ in range(G.edges[e]["m"])]
    if any(a == b for a,b in E) or len(F)-len(E) > 1:
        return
    if len(F) > len(E):
        i = next(i for i,e in enumerate(E) if G.edges[e]["m"] == 2)
        candidates = [(i,i)]
    else:
        triangles = [{edge(a,b),edge(b,c),edge(a,c)}
                     for a,b in E for c in G[a] if b < c and c in G[b]]
        candidates = [(i,j) for i in range(len(E)) for j in range(i+1,len(E))
                      if all(E[i] in T or E[j] in T for T in triangles)]
    for i,j in pair_reps(G,candidates):
        R = F.copy()
        R.remove(E[i]); R.remove(E[j])
        (a,b),(c,d) = E[i],E[j]
        H = make_graph(n+2, R + [(a,n),(b,n),(c,n+1),(d,n+1),(n,n+1)])
        if not nx.check_planarity(H)[0]:
            continue
        H.remove_edge(n,n+1)
        if not any(nx.triangles(H).values()):
            yield H

def columns(G, interior):
    # Every independent set can be enlarged on interior vertices until it
    # dominates the interior. Excess interior marginals can later be thinned.
    n = len(G)
    S = [(0,0)]
    for v in range(n):
        bit = 1 << v
        N = bit | sum(1 << u for u in G[v])
        S += [(m|bit,dom|N) for m,dom in S if not dom & bit]
    masks = np.array([m for m,d in S if d & interior == interior], dtype=np.int64)
    A = ((masks[None,:] >> np.arange(n)[:,None]) & 1).astype(np.int64)
    return masks,A

def ints(vals):
    f = [Q(float(v)).limit_denominator(10**7) for v in vals]
    d = lcm(*(x.denominator for x in f))
    return d,[int(x*d) for x in f]

def endpoints(H):
    n = len(H)
    masks,A = columns(H,(1<<(n-2))-1)
    B = np.vstack([np.ones(len(masks),dtype=np.int64),A[-2:],A[:-2]])
    c = A[-2]*A[-1]
    result = []
    for s in (1,-1):
        r = linprog(s*c,A_eq=B[:3],b_eq=[1,3/8,3/8],A_ub=-B[3:],
                    b_ub=np.full(n-2,-3/8),method="highs-ds")
        if r.status == 2:
            return None
        assert r.success,r.message
        J = np.flatnonzero(r.x > 0)
        D,p = ints(r.x[J])
        E,y = ints(np.r_[r.eqlin.marginals,-r.ineqlin.marginals])
        mass = B[:,J].astype(object) @ p
        assert min(p)>=0 and mass[0]==D and all(8*k==3*D for k in mass[1:3])
        assert all(8*k>=3*D for k in mass[3:]) and min(y[3:])>=0
        assert all(np.array(y,dtype=object) @ B <= s*E*c.astype(object))
        t = Q(sum(k*int(c[j]) for j,k in zip(J,p)),D)
        assert s*t == Q(8*y[0]+3*sum(y[1:]),8*E)
        result.append((t,(D,[(int(masks[j]),k) for j,k in zip(J,p)]),(E,y)))
    return result

def obstruction(H,length):
    K = H.copy()
    n = len(K)
    if length:
        nx.add_path(K,[n-2]+list(range(n,n+length-1))+[n-1])
    assert nx.check_planarity(K)[0] and not any(nx.triangles(K).values())
    assert max(dict(K.degree()).values()) <= 3
    masks,A = columns(K,(1<<len(K))-1)
    r = linprog(-np.ones(len(K)),A_ub=A.T,b_ub=np.ones(len(masks)),method="highs-ds")
    assert r.success,r.message
    _,w = ints(r.x)
    scores = np.array(w,dtype=object) @ A
    alpha = int(max(scores))
    assert min(w)>=0 and 8*alpha < 3*sum(w)
    print("STRICT",length,sorted(edge(*e) for e in K.edges),w,sum(w),alpha,
          int(masks[np.argmax(scores)]),3*sum(w)-8*alpha,flush=True)
    raise SystemExit

parents = [make_graph(2,[(0,1)]*3),make_graph(2,[(0,0),(0,1),(1,1)])]
for n in range(2,17,2):
    if n>2:
        parents = grow(parents)
    print("parent order",n,"planar cubic multigraphs with <=2 defects",len(parents),
          "simple",sum(all(a!=b and G.edges[a,b]["m"]==1 for a,b in G.edges)
                       for G in parents),"elapsed",round(monotonic()-start,1),flush=True)
    if n<12:
        continue
    hist = Counter()
    best = {}
    finished = 0
    for G in parents:
        for H in marked_pieces(G):
            sol = endpoints(H)
            if sol is None:
                obstruction(H,0)
            L,U = sol[0][0],sol[1][0]
            hist[L,U] += 1
            if U<Q(1,8) or L>Q(1,4):
                obstruction(H,2 if U<Q(1,8) else 3)
            for name,rank in (("min U",(U,-L)),("max L",(-L,U)),("min width",(U-L,U))):
                rank += (sum(len(z[1][1]) for z in sol),)
                if name not in best or rank<best[name][0]:
                    best[name] = rank,H,sol
        finished += 1
        if monotonic()-start > 260:
            break
    print("H order",n+2,"parents processed",finished,"/",len(parents),
          "classes",sum(hist.values()),"hist",
          sorted((str(l),str(u),k) for (l,u),k in hist.items()),flush=True)
    for name,(rank,H,sol) in best.items():
        print(name,nx.to_graph6_bytes(H,header=False).strip().decode(),
              "terminals",n,n+1,[(str(t),p,y) for t,p,y in sol],flush=True)
    if finished < len(parents) or monotonic()-start>210:
        break
```
