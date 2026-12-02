```python
from itertools import combinations
from collections import Counter
from math import comb
from time import monotonic
from threading import Timer
import networkx as nx
from pysat.card import CardEnc, EncType
from pysat.solvers import Solver

start = monotonic()
atlas = nx.graph_atlas_g()

def ind(g):
    edges = [(1<<i)|(1<<j) for i,j in g.edges()]
    return [s for s in range(1<<len(g)) if all(s&e!=e for e in edges)]

# Independently check coverage of all labelled six-vertex graphs by orbit sizes.
six = [g for g in atlas if len(g)==6]
from math import factorial
assert sum(factorial(6)//sum(1 for _ in nx.isomorphism.GraphMatcher(g,g).isomorphisms_iter())
           for g in six)==2**15
assert all(not nx.is_isomorphic(a,b) for a,b in combinations(six,2)
           if sorted(dict(a.degree()).values())==sorted(dict(b.degree()).values()))

# A 12-vertex H with red triangle number zero, alpha(red)<=5 and >=28
# red edges must have a degree-5 vertex. At the other six vertices the
# capacity bound 23-e(G) <= sum row sizes <= 30-2e(G) implies e(G)<=7.
H = []
for g in six:
    if any(nx.triangles(g).values()): continue
    I = ind(g)
    eg = g.number_of_edges()
    if eg>7 or max(s.bit_count() for s in I)>4: continue
    rows = sorted(I,key=lambda s:(-s.bit_count(),s))
    deg = [g.degree(j) for j in range(6)]
    def visit(A,lo,total):
        rem = 5-len(A)
        if rem==0:
            if total+eg+5<28: return
            if any(s.bit_count()+sum(s&r==0 for r in A)>5 for s in I): return
            h = nx.Graph()
            h.add_nodes_from(range(12))
            h.add_edges_from(g.edges())
            for i,r in enumerate(A,6):
                h.add_edge(11,i)
                h.add_edges_from((i,j) for j in range(6) if r>>j&1)
            if not any(nx.is_isomorphic(h,f) for f in H):
                H.append(h)
            return
        for t in range(lo,len(rows)):
            r = rows[t]
            d = r.bit_count()
            if total+rem*d+eg+5<28: break
            js = [j for j in range(6) if r>>j&1]
            if any(deg[j]==5 for j in js): continue
            for j in js: deg[j]+=1
            visit(A+[r],t,total+d)
            for j in js: deg[j]-=1
    visit([],0,0)
print("exhaustive red H representatives, bits lexicographic LSB-first:",
      [hex(sum(1<<i for i,p in enumerate(combinations(range(12),2)) if h.has_edge(*p))) for h in H],
      flush=True)

def replay(C,proof,deadline):
    with Solver(name="m22",bootstrap_with=C) as ch:
        for i,line in enumerate(proof):
            if i%500==0 and monotonic()>deadline: return False
            if line.startswith("d"): continue
            cl = list(map(int,line.split()))
            if not cl or cl.pop()!=0: return False
            ok,_ = ch.propagate(assumptions=[-x for x in cl])
            if ok: return False
            if not cl: return True
            ch.add_clause(cl)
        ok,_ = ch.propagate()
        return not ok

def avoid_cliques(g,k):
    return not any(all(g.has_edge(*p) for p in combinations(A,2))
                   for A in combinations(g,k))

U = [u for u in six if max(s.bit_count() for s in ind(u))<=4 and avoid_cliques(u,4)]
def qvectors(u,cap):
    # q_j = number of cross-blue edges to j. A red pair/triangle
    # requires its cross-blue neighborhoods to cover >=7/12 vertices of H.
    ds = tuple(u.degree(j) for j in range(6))
    tris = [T for T in combinations(range(6),3) if all(u.has_edge(*p) for p in combinations(T,2))]
    q = list(ds)
    def rec(j,budget):
        if j==6:
            if all(q[a]+q[b]>=7 for a,b in u.edges()) and all(sum(q[a] for a in T)>=12 for T in tris):
                yield tuple(q)
            return
        for extra in range(min(budget,12-ds[j])+1):
            q[j] = ds[j]+extra
            yield from rec(j+1,budget-extra)
        q[j] = ds[j]
    if cap>=sum(ds): yield from rec(0,cap-sum(ds))

def cross(h,u,q):
    # Fix the six degrees in addition to the two unordered graphs.
    x = lambda i,j: 1+6*i+j
    C = []
    top = 72
    for j,d in enumerate(q):
        enc = CardEnc.equals([x(i,j) for i in range(12)],bound=d,top_id=top,
                             encoding=EncType.seqcounter)
        top = max(top,enc.nv)
        C.extend(enc.clauses)
    for j,k in u.edges():
        C.extend([x(a,j),x(a,k),x(b,j),x(b,k)] for a,b in h.edges())
    for T in combinations(range(6),3):
        if all(u.has_edge(*p) for p in combinations(T,2)):
            C.extend([x(i,j) for j in T] for i in range(12))
    for a in ind(h):
        for b in ind(u):
            if a and b and a.bit_count()+b.bit_count()==6:
                C.append([-x(i,j) for i in range(12) if a>>i&1
                          for j in range(6) if b>>j&1])
    with Solver(name="g4",bootstrap_with=C,with_proof=True) as S:
        S.conf_budget(180000)
        ans = S.solve_limited()
        if ans is False:
            return "checked" if replay(C,S.get_proof(),start+100) else "unchecked"
        return str(ans)

stats = Counter()
for h in H:
    for u in U:
        cap = h.number_of_edges()+u.number_of_edges()-21
        Q = list(qvectors(u,cap))
        if not Q: stats["no degree vector"]+=1
        else: stats["skeleton pairs requiring SAT"]+=1
        for q in Q:
            stats[cross(h,u,q) if monotonic()<start+95 else "deadline"]+=1
checked19 = not any(k in stats for k in ("deadline","unchecked","True","None"))
print("19-vertex exhaustive partition:",dict(stats),"checked upper bound:",checked19,
      "seconds",round(monotonic()-start,2),flush=True)

def peel(n,k,delta,prev=None):
    E = {p:v for v,p in enumerate(combinations(range(n),2),1)}
    C = [[E[p] for p in combinations(A,2)] for A in combinations(range(n),k)]
    top = len(E)
    def gate(a,b,mul):
        nonlocal top
        if not a or not b: return 0 if mul else a or b
        top += 1
        if mul: C.extend(([-top,a],[-top,b],[top,-a,-b]))
        else: C.extend(([top,-a],[top,-b],[-top,a,b]))
        return top
    T = E
    slots = []
    for r in range(4):
        Next = {}
        for v in range(n):
            seen = 0
            scan = ((i,v) for i in range(v)) if r%2==0 else ((v,j) for j in reversed(range(v+1,n)))
            for p in scan:
                if p not in T: continue
                new = gate(seen,T[p],True)
                if new: Next[p]=new
                seen = gate(seen,T[p],False)
            if seen: slots.append(seen)
        T = Next
    C.extend([-v] for v in T.values())
    assert len(slots)==4*n-10
    for i in range(n):
        xs = [E[min(i,j),max(i,j)] for j in range(n) if i!=j]
        enc = CardEnc.atleast(xs,bound=delta,top_id=top,encoding=EncType.seqcounter)
        top = max(top,enc.nv)
        C.extend(enc.clauses)
    # Every active slot deletes exactly one blue edge; no others remain.
    deficit = len(slots)-(n*delta+1)//2
    enc = CardEnc.atmost([-v for v in slots],bound=deficit,top_id=top,encoding=EncType.seqcounter)
    top = max(top,enc.nv)
    C.extend(enc.clauses)
    if prev is not None:
        # Force the complementary case min degree=delta, via a witness.
        witnesses = []
        for i in range(n):
            top+=1
            t = top
            witnesses.append(t)
            xs = [E[min(i,j),max(i,j)] for j in range(n) if i!=j]
            enc = CardEnc.atmost(xs,bound=delta,top_id=top,encoding=EncType.seqcounter)
            top = max(top,enc.nv)
            C.extend([-t,*cl] for cl in enc.clauses)
        C.append(witnesses)
    return E,C,deficit

def audit(n,m):
    red = {p for t,p in enumerate(combinations(range(n),2)) if m>>t&1}
    K = sum(all(p in red for p in combinations(A,2)) for A in combinations(range(n),5))
    P = sum(all(p not in red for p in ((a,f),(b,f),(b,e),(c,e),(c,d)))
            for a,b,c,d,e,f in combinations(range(n),6))
    print("DIRECT",n,hex(m),K,"/",comb(n,5),P,"/",comb(n,6),flush=True)
    assert K==P==0

seed = int("9983f5ea77f533bddeeffbbbfdff5bfeaea5fbbdbffc2f377f7fffa1def2b8eefef8fff800",16)
def run(n,delta,exact,seconds,hint):
    E,C,deficit = peel(n,5,delta,exact or None)
    with Solver(name="g4",bootstrap_with=C,with_proof=True) as S:
        S.set_phases([-v if hint>>(v-1)&1 else v for v in E.values()])
        timer = Timer(max(.05,min(seconds,start+262-monotonic())),S.interrupt)
        timer.start()
        try:
            ans = S.solve_limited(expect_interrupt=True)
        finally:
            timer.cancel()
            timer.join()
        print("peeling",n,"min blue degree",("=" if exact else ">="),delta,
              "deficit <=",deficit,"ans",ans,"conflicts",S.accum_stats()["conflicts"],flush=True)
        if ans is False:
            proof = S.get_proof()
            ok = replay(C,proof,min(start+286,monotonic()+35))
            print("independent RUP",ok,"records",len(proof),flush=True)
            return ok,None
        if ans is True:
            pos = set(S.get_model())
            m = sum(1<<(v-1) for v in E.values() if v not in pos)
            audit(n,m)
            return False,m
        return False,None

a,m = run(25,7,False,76,seed)
if m is None:
    b,m = run(25,6,True,106,seed)
    print("coverage at 25: min>=6 proved",checked19,"min>=7 certified",a,"min=6 certified",b,flush=True)
if m is not None:
    oldred = {p for t,p in enumerate(combinations(range(25),2)) if m>>t&1}
    hint = sum(1<<t for t,p in enumerate(combinations(range(26),2)) if p in oldred or p[1]==25)
    run(26,7 if checked19 else 1,False,max(1,start+260-monotonic()),hint)
```
