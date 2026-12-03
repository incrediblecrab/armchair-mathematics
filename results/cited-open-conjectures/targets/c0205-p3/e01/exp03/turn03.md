```python
from itertools import combinations
from collections import Counter
from threading import Timer
from time import monotonic
from pysat.formula import IDPool
from pysat.card import CardEnc, EncType
from pysat.solvers import Glucose4

# Search all terminal deletion orders at once: any feasible terminal
# graph is reached by scanning its absent arcs first and retained arcs last.
V = tuple(range(11))
H = tuple(range(3))
P = tuple(range(3, 11))
E = [(u,v) for u in V for v in V if u != v and (u in P or v in P)]

# Necessary pruning from the paper's heavy-arc forest theorem, applied
# AFTER replication. Contract all hub copies in the heavy bipartite
# representation of one petal to a single root. The result is a forest:
# a private cycle already contradicts the theorem, and any path between
# distinct hub copies makes a cycle using a second identical petal.
#
# With zero joint vertices, let a,b,c count high-out-only, high-in-only,
# and high-both private vertices. If q counts low-out -> low-in arcs,
# the number h of heavy arcs per copy satisfies
#   3 + max(a,b) + 4*c + q <= h <= a+b+2*c = 8+c.
# Indeed each hub must send and receive >=1 arc per copy; the low-in
# vertices absorb exactly 3*a arcs, q of them from low-out vertices.
# Reverse for the other bound. This leaves exactly the following cases.
cases = [(a,b,c,q) for a in range(9) for b in range(a,9) for c in range(9)
         for q in range(9) if a+b+c == 8 and 3+b+4*c+q <= 8+c]
print("all zero-joint degree cases up to reversal:", cases, flush=True)

def build(a,b,q):
    A, B = P[:a], P[a:]
    pool, f = IDPool(), []
    arc = {e:pool.id(e) for e in E}
    def atmost(ls,k):
        if k < len(ls):
            f.extend(CardEnc.atmost(ls,k,vpool=pool,encoding=EncType.seqcounter).clauses)
    def atleast(ls,k):
        if k:
            atmost([-z for z in ls],len(ls)-k)
    def exactly(ls,k):
        atmost(ls,k)
        atleast(ls,k)
    def out(v): return [z for (x,y),z in arc.items() if x == v]
    def inc(v): return [z for (x,y),z in arc.items() if y == v]
    for v in A:
        atleast(out(v),4); exactly(inc(v),3)
    for v in B:
        exactly(out(v),3); atleast(inc(v),4)
    for v in H:
        f += [out(v),inc(v)]
        if q == 0:
            f += [[arc[v,y] for y in A], [arc[x,v] for x in B]]
    exactly([arc[x,y] for x in B for y in A],q)
    heavy = [e for e in E if e[0] not in B and e[1] not in A]
    atmost([arc[e] for e in heavy],8)
    atmost([arc[h,v] for h in H for v in P],8-a-q)
    atmost([arc[v,h] for h in H for v in P],8-b-q)

    # Encode the rooted forest, including parallel edges at the root.
    links = {tuple(sorted((x,y))):arc[x,y] for x in A for y in B}
    for v in P:
        ls = [arc[v,h] if v in A else arc[h,v] for h in H]
        atmost(ls,1)
        z = pool.id()
        for w in ls: f.append([-w,z])
        f.append([-z]+ls)
        links[0,v] = z
    nod = (0,)+P
    adj = {v:[] for v in nod}
    for (x,y),z in links.items():
        adj[x].append((y,z)); adj[y].append((x,z))
    def cycles(start,path,edges):
        for y,z in adj[path[-1]]:
            if y == start and len(path)>=3 and path[1]<path[-1]:
                f.append([-w for w in edges+[z]])
            elif y>start and y not in path:
                cycles(start,path+[y],edges+[z])
    for v in nod: cycles(v,[v],[])

    # All directed cuts after two vertex deletions. Singleton shores
    # already follow from semidegree >=3 (including the protected clique).
    full = (1<<11)-1
    vs = [tuple(i for i in V if m>>i&1) for m in range(full+1)]
    for i,j in combinations(V,2):
        rem = full ^ (1<<i) ^ (1<<j)
        m = (rem-1)&rem
        while m:
            t = rem^m
            if len(vs[m])>=2 and len(vs[t])>=2 and not (m&7 and t&7):
                f.append([arc[x,y] for x in vs[m] for y in vs[t]])
            m = (m-1)&rem

    # Every active heavy arc needs an exact separator of size <=2.
    # Variables T,S encode the head shore and deleted vertices; the
    # complement is the tail shore. For absent e, T=S=empty is feasible.
    for x,y in heavy:
        e = arc[x,y]
        T = [pool.id() for v in V]
        S = [pool.id() for v in V]
        f += [[-T[x]],[-T[y],e],[-e,T[y]],[-S[x]],[-S[y]]]
        sels = [S[v] for v in V if v not in (x,y)]
        atmost(sels,2)
        for v in V:
            f += [[-T[v],-S[v]],[-T[v],e],[-S[v],e]]
        for u in V:
            if u == y: continue
            for v in V:
                if v == x or v == u or (u,v)==(x,y): continue
                cl = [T[u],S[u],-T[v]]
                if (u,v) in arc: cl.append(-arc[u,v])
                f.append(cl)

    # Exact lex-leaders for individual transpositions of equivalent
    # vertices. A lex-minimal representative always meets them all.
    ordered = sorted(E,key=lambda e:(not(e[0] in H or e[1] in H),
                                     not(e[0] in B and e[1] in A),e))
    idx = {e:i for i,e in enumerate(ordered)}
    for group in (H,A,B):
        for i,j in combinations(group,2):
            def perm(v): return j if v==i else i if v==j else v
            prev = None
            for x,y in ordered:
                w = perm(x),perm(y)
                if idx[x,y] >= idx[w]: continue
                l,r = arc[x,y],arc[w]
                cond = [] if prev is None else [-prev]
                f.append(cond+[-l,r])
                nxt = pool.id()
                f.extend([cond+[l,r,nxt],cond+[-l,-r,nxt]])
                prev = nxt
    return arc,f

def certify(rows):
    full = (1<<11)-1
    def reach(x,ban,e=None):
        seen = front = 1<<x
        while front:
            bit = front & -front; front ^= bit
            u = bit.bit_length()-1
            targets = rows[u]
            if e and u==e[0]: targets &= ~(1<<e[1])
            new = targets & ~ban & ~seen
            front |= new; seen |= new
        return seen
    dels = [sum(1<<v for v in s) for k in range(3) for s in combinations(V,k)]
    assert all(reach(min(v for v in V if not s>>v&1),s) == (full^s)
               and all(reach(v,s)==(full^s) for v in V if not s>>v&1)
               for s in dels)
    cert = {}
    for x,y in E:
        if rows[x]>>y&1:
            cert[x,y] = next(s for s in dels if not (s>>x&1 or s>>y&1)
                             and not (reach(x,s,(x,y))>>y&1))
    print("verified local masks:",rows,"separators:",cert,flush=True)

for a,b,c,q in cases:
    arc,f = build(a,b,q)
    with Glucose4(bootstrap_with=f) as solver:
        clock = monotonic()
        timer = Timer(80,solver.interrupt)
        timer.start()
        try:
            ans = solver.solve_limited(expect_interrupt=True)
        finally:
            timer.cancel()
            timer.join()
        print("case",(a,b,c,q),{True:"SAT",False:"UNSAT",None:"unresolved"}[ans],
              "clauses",len(f),"conflicts",solver.accum_stats()["conflicts"],
              "seconds",round(monotonic()-clock,2),flush=True)
        if ans:
            model = set(solver.get_model())
            rows = [sum(1<<v for v in V if v!=u and
                        ((u in H and v in H) or arc[u,v] in model)) for u in V]
            certify(rows)
            break
```
