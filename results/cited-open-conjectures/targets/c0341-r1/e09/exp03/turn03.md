```python
import time
from itertools import combinations
from functools import lru_cache
import networkx as nx
from pysat.card import ITotalizer
from pysat.solvers import Solver

# Original equator 0,...,5; poles 6,7. Midpoint labels follow lexicographic
# order of the undirected core edges. Allow deletion of ANY refined edge.
def edge(a,b):
    return tuple(sorted((a,b)))

faces = [(p,i,(i+1)%6) for p in (6,7) for i in range(6)]
core = sorted({edge(a,b) for F in faces for a,b in combinations(F,2)})
mid = {e:i+8 for i,e in enumerate(core)}
T = nx.Graph()
for (a,b),v in mid.items():
    T.add_edges_from([(a,v),(b,v)])
for F in faces:
    T.add_edges_from(combinations([mid[edge(a,b)] for a,b in combinations(F,2)],2))
E = sorted(edge(a,b) for a,b in T.edges)
n,m = len(T),len(E)
idx = {e:i for i,e in enumerate(E)}
assert (n,m)==(26,72) and nx.check_planarity(T)[0]
N = [sum(1<<j for j in T[i]) for i in range(n)]
def bits(S):
    while S:
        b = S & -S
        yield b.bit_length()-1
        S -= b

def cycles(h):
    out = []
    def walk(P):
        if len(P)==h:
            if P[-1] in T[P[0]] and P[1]<P[-1]:
                out.append(tuple(idx[edge(a,b)] for a,b in zip(P,P[1:]+P[:1])))
            return
        for u in T[P[-1]]:
            if u>P[0] and u not in P:
                walk(P+[u])
    for u in range(n):
        walk([u])
    return out

tri,pent = cycles(3),cycles(5)
squares = set()
for u,v in E:
    a,b = sorted(set(T[u]) & set(T[v]))
    squares.add(tuple(sorted(idx[edge(x,y)] for x,y in [(a,u),(u,b),(b,v),(v,a)])))
print("ambient n,m, triangles, two-face quadrilaterals, pentagons:",
      n,m,len(tri),len(squares),len(pent),flush=True)

# For |S|=q+1, B must keep some ambient edge induced by S.
# Preload the inclusion-minimal such clauses with at most five literals.
local = []
for v in range(n):
    dic = {0:0}
    for u in T[v]:
        for old,val in list(dic.items()):
            dic[old|(1<<u)] = val | (1<<idx[edge(u,v)])
    local.append(dic)
def edge_mask(S):
    A = 0
    while S:
        b = S & -S
        v = b.bit_length()-1
        S ^= b
        A |= local[v][N[v]&S]
    return A

def small_cuts(q):
    found = set()
    def rec(start,left,S,A):
        if not left:
            found.add(A)
            return
        for u in range(start,n-left+1):
            B = A | local[u][S&N[u]]
            if B.bit_count()<=5:
                rec(u+1,left-1,S|(1<<u),B)
    rec(0,q+1,0,0)
    minimal = set()
    for A in sorted(found,key=int.bit_count):
        sub = (A-1)&A
        while sub and sub not in minimal:
            sub = (sub-1)&A
        if not sub and 0 not in minimal:
            minimal.add(A)
    return minimal

def lex_leaders(top):
    cnf = []
    for sign in (-1,1):
        for off in range(6):
            for flip in range(2):
                P = [(sign*i+off)%6 for i in range(6)]+[6+flip,7-flip]
                P += [mid[edge(P[a],P[b])] for a,b in core]
                eq = None
                for i,(a,b) in enumerate(E):
                    x,y = i+1,idx[edge(P[a],P[b])]+1
                    if x==y:
                        continue
                    guard = [] if eq is None else [-eq]
                    cnf.append(guard+[-x,y])
                    top += 1
                    cnf.extend([guard+[x,y,top],guard+[-x,-y,top]])
                    eq = top
    return top,cnf

def og(G):
    D = nx.Graph()
    D.add_nodes_from((v,i) for v in G for i in range(2))
    for a,b in G.edges:
        D.add_edges_from([((a,0),(b,1)),((a,1),(b,0))])
    return min((nx.single_source_shortest_path_length(D,(v,0)).get((v,1),10**6)
                for v in G),default=10**6)

def verify(B,F):
    H = B.copy()
    for a,b in F:
        z = len(H)
        H.remove_edge(a,b)
        nx.add_path(H,[a,z,z+1,b])
    A = max(map(len,nx.find_cliques(nx.complement(B))))
    assert og(B)>=5 and og(H)>=7 and nx.check_planarity(H)[0]
    assert max(map(len,nx.find_cliques(nx.complement(H))))==A+len(F)
    print("seed kept edge indices",sorted(idx[edge(a,b)] for a,b in B.edges),
          "stretch-one edges",sorted(F),"A,D,og,margin",
          A,len(F),og(H),2*n-5*A-len(F),flush=True)

def run(q, queries):
    # b=kept in B; f=stretched; u=kept and unstretched.
    b = [i+1 for i in range(m)]
    f = [i+1+m for i in range(m)]
    u = [i+1+2*m for i in range(m)]
    top,cnf = lex_leaders(3*m)
    for x,y,z in zip(b,f,u):
        cnf.extend([[-y,x],[-z,x],[-z,-y],[-x,y,z]])
    cnf.extend([-b[i] for i in C] for C in tri)
    cnf.extend([-u[i] for i in C] for C in pent)
    if q==9:
        # 26/9 attains Theorem 3. A facial square would fold to 25 vertices
        # and give chi_f <= 75/26 < 26/9. Every square below is empty on
        # its two-face side, so it cannot survive in a triangle-free seed.
        cnf.extend([-b[i] for i in C] for C in squares)
    known = small_cuts(q)
    cnf.extend([b[i] for i in bits(A)] for A in known)
    print("q, preloaded short cuts",q,len(known),flush=True)
    ub = max(cap for cap,secs in queries if cap is not None)
    with ITotalizer(lits=f,ubound=ub,top_id=top) as tot:
        with Solver(name='cadical195',bootstrap_with=cnf+tot.cnf.clauses) as sol:
            sol.set_phases(b+[-y for y in f])
            for cap,secs in queries:
                end = time.monotonic()+secs
                assume = [] if cap is None else [-tot.rhs[cap]]
                it = 0
                while time.monotonic()<end:
                    sol.conf_budget(3000)
                    ok = sol.solve_limited(assumptions=assume)
                    if ok is None:
                        continue
                    if not ok:
                        print("q,cap",q,cap,"UNSAT; models cut",it,
                              "total independent-set clauses",len(known),flush=True)
                        break
                    M = set(sol.get_model())
                    B = nx.Graph()
                    B.add_nodes_from(range(n))
                    B.add_edges_from(E[i] for i in range(m) if b[i] in M)
                    F = [E[i] for i in range(m) if f[i] in M]
                    new = set()
                    for I in nx.find_cliques(nx.complement(B)):
                        if len(I)<=q:
                            continue
                        for J in combinations(sorted(I),q+1):
                            A = edge_mask(sum(1<<j for j in J))
                            new.add(A)
                            if len(new)>=3000:
                                break
                        if len(new)>=3000:
                            break
                    if not new:
                        print("q,cap",q,cap,"SAT",flush=True)
                        verify(B,F)
                        break
                    assert not new & known
                    for A in sorted(new,key=lambda a:(a.bit_count(),a)):
                        sol.add_clause([b[i] for i in bits(A)])
                    known.update(new)
                    it += 1
                else:
                    print("q,cap",q,cap,"UNRESOLVED; models cut",it,
                          "total independent-set clauses",len(known),flush=True)

# alpha>=9 by Theorem 3; alpha>=11 cannot work at k=2 with unit weights.
# First try exactly the two remaining strict-test budgets; also look for
# tight seeds even if they do not pass that test.
run(9, [(6,68),(None,35)])
run(10, [(1,100)])
```
