```python
from collections import Counter
from fractions import Fraction as Q
from functools import cache
from itertools import combinations
from math import lcm
from threading import Timer
from time import monotonic
import networkx as nx
import numpy as np
from scipy.optimize import linprog
from pysat.solvers import Solver

def from6(s):
    return nx.from_graph6_bytes(s.encode())

def lift(G, signing):
    n = len(G)
    uf = nx.utils.UnionFind(range(n))
    H = nx.empty_graph(2*n)
    j = 0
    for u,v in sorted(tuple(sorted(e)) for e in G.edges()):
        if uf[u] != uf[v]:
            uf.union(u,v)
            s = 0
        else:
            s = (signing >> j) & 1
            j += 1
        H.add_edge(u,v+n*s)
        H.add_edge(u+n,v+n*(1-s))
    assert 0 <= signing < 1<<j
    return H

def bits(s):
    while s:
        b = s & -s
        yield b.bit_length()-1
        s ^= b

def mwis_oracle(G):
    N = len(G)
    full = (1<<N)-1
    adj = [sum(1<<u for u in G[v]) for v in range(N)]
    @cache
    def branch(s):
        v = max(bits(s), key=lambda i:(s & adj[i]).bit_count())
        t = s ^ (1<<v)
        return v,t,t & ~adj[v]
    def solve(w):
        # Integer ordering: weight first, then size, then the actual set mask.
        unit = 1<<N
        val = [((int(a)*(N+1)+1)*unit)+(1<<v) for v,a in enumerate(w)]
        @cache
        def rec(s):
            if not s:
                return 0
            v,t,u = branch(s)
            return max(rec(t),val[v]+rec(u))
        ans = rec(full) & full
        rec.cache_clear()
        assert all(not (adj[v]&ans) for v in bits(ans))
        return sum(w[v] for v in bits(ans)),ans
    return solve

def integerize(xs):
    d = lcm(*(x.denominator for x in xs))
    return d,[int(d*x) for x in xs]

def optimize(code, mask):
    G = from6(code)
    H = lift(G,mask)
    n = len(G)
    assert nx.is_connected(H) and not nx.is_bipartite(H) and nx.check_planarity(H)[0]
    assert max(dict(H.degree()).values()) <= 3 and not any(nx.triangles(H).values())
    mw = mwis_oracle(H)
    alpha,_ = mw([1]*(2*n))
    def profile(S):
        return tuple(((S>>i)&1)+((S>>(n+i))&1) for i in range(n))
    rows = {}
    for i in range(n):
        S = (1<<i)|(1<<(i+n))
        rows[profile(S)] = S
    while True:
        R = list(rows)
        lp = linprog([-2]*n, A_ub=np.array(R), b_ub=np.ones(len(R)),
                     bounds=(0,None),method="highs-ds")
        assert lp.success,lp.message
        w = [Q(float(max(x,0))).limit_denominator(1000000) for x in lp.x]
        den,wi = integerize(w)
        A,S = mw(wi+wi)
        r = profile(S)
        if A > den and r not in rows:
            rows[r] = S
            continue
        lower = Q(2*sum(wi),A)
        ys = [Q(float(max(0,-x))).limit_denominator(1000000)
              for x in lp.ineqlin.marginals]
        D,counts = integerize(ys)
        law = [(rows[r],c) for r,c in zip(R,counts) if c]
        hits = [sum(c*profile(s)[i] for s,c in law) for i in range(n)]
        upper = Q(2*sum(counts),min(hits))
        assert lower == upper,(lower,upper)
        for s,c in law:
            assert c>0 and all(not (s>>u & s>>v & 1) for u,v in H.edges())
        print("EXACT",repr(code),"signing",mask,"alpha",alpha,"chi",str(lower),
              "fiber weights",wi,"W",2*sum(wi),"A",A,"maximizer",S,
              "profile cuts",len(rows),flush=True)
        print("LAW (integer lift mask,multiplicity), then fair sheet swap:",law,
              "sum",sum(counts),"minimum fiber hits",min(hits),flush=True)
        return

optimize('MhCKK@?GO`@A@Q?h?',133)
optimize('RUOh?cH@?C_D_?O?_A??H??c??G?BG',385)

# Recover F22 without assuming Hamiltonicity. Prescribe disjoint cycles
# and complete them by a matching. Encode alpha<=8 by hitting every
# independent 9-set of the prescribed cycles with a matching edge.
def partitions(n,lo=4):
    if not n:
        yield ()
    for a in range(lo,n+1):
        for p in partitions(n-a,a):
            yield (a,)+p

def find22(parts, seconds, perfect=True, solver_name="g4"):
    n = 22
    F = nx.empty_graph(n)
    off = 0
    groups = []
    for a in parts:
        C = list(range(off,off+a))
        groups.append(C)
        F.add_edges_from(zip(C,C[1:]+C[:1]))
        off += a
    assert off == n
    edge = [(i,j) for i,j in combinations(range(n),2)
            if not F.has_edge(i,j) and not (set(F[i])&set(F[j]))]
    idx = {e:i+1 for i,e in enumerate(edge)}
    cnf = []
    for v in range(n):
        row = [k for e,k in idx.items() if v in e]
        cnf.extend([[-x,-y] for x,y in combinations(row,2)])
        if perfect:
            cnf.append(row)
    neigh = [sum(1<<u for u in F[v]) for v in range(n)]
    def hit(s,chosen):
        if len(chosen)==9:
            cnf.append([idx[e] for e in combinations(chosen,2) if e in idx])
            return
        while s.bit_count()>=9-len(chosen):
            b = s & -s
            s ^= b
            v = b.bit_length()-1
            hit(s & ~neigh[v],chosen+[v])
    hit((1<<n)-1,[])
    if len(parts)==2:
        cnf.append([idx[0,parts[0]]])
    with Solver(name=solver_name,bootstrap_with=cnf) as sol:
        timer = Timer(seconds,sol.interrupt)
        timer.start()
        try:
            while True:
                ok = sol.solve_limited(expect_interrupt=True)
                if ok is not True:
                    return None,("UNSAT" if ok is False else "timeout")
                pos = {k for k in sol.get_model() if k>0}
                G = F.copy()
                G.add_edges_from(e for e,k in idx.items() if k in pos)
                if nx.is_connected(G) and nx.is_biconnected(G):
                    assert not any(nx.triangles(G).values())
                    m = mwis_oracle(G)
                    assert m([1]*n)[0] == 8
                    # A proper embedded F11 or F19 has at most one edge
                    # leaving it; cubic F14 has none. Biconnectivity
                    # thus rules out all five smaller exceptions.
                    for e in list(G.edges()):
                        G.remove_edge(*e)
                        if mwis_oracle(G)([1]*n)[0] > 8:
                            G.add_edge(*e)
                    assert nx.is_biconnected(G) and not nx.check_planarity(G)[0]
                    return nx.to_graph6_bytes(G,header=False).decode().strip(),"found"
                if not nx.is_connected(G):
                    side = next(iter(nx.connected_components(G)))
                    avoid = set()
                else:
                    v = next(nx.articulation_points(G))
                    J = G.copy()
                    J.remove_node(v)
                    side = next(iter(nx.connected_components(J)))
                    avoid = {v}
                sol.add_clause([k for (u,v),k in idx.items() if u not in avoid
                                and v not in avoid and ((u in side)!=(v in side))])
        finally:
            timer.cancel()
            timer.join()

start = monotonic()
found = None
ps = sorted(partitions(22),key=lambda p:(len(p),max(p)-min(p)))
for perfect in (True,False):
    for parts in ps:
        if perfect and parts==(22,):
            continue
        if monotonic()-start > 190:
            break
        found,status = find22(parts,4,perfect)
        print("factor",parts,"perfect" if perfect else "partial",status,flush=True)
        if found:
            break
    if found or monotonic()-start > 190:
        break
if found:
    G = from6(found)
    print("BASE22",repr(found),"edges",G.number_of_edges(),
          "degree-two",[v for v in G if G.degree(v)==2],flush=True)
    total = 1<<(G.number_of_edges()-len(G)+1)
    planar = []
    for mask in range(1,total):
        H = lift(G,mask)
        if nx.check_planarity(H)[0]:
            planar.append((mask,nx.is_bipartite(H)))
    print("F22 SIGNINGS",total,"planar (mask,bipartite)",planar,flush=True)
    for mask,bip in planar:
        if not bip:
            optimize(found,mask)
else:
    print("F22 not yet recovered",flush=True)
```
