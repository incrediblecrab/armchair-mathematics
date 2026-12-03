```python
from itertools import combinations, product, permutations
from collections import Counter
from time import monotonic
from math import comb
from pysat.solvers import Solver
from pysat.formula import IDPool
from pysat.card import CardEnc, EncType

start = monotonic()
N = 25
V = range(N)
E = list(combinations(V,2))
tri = list(combinations(V,3))

# Factor the triangle-rank search: first forget the physical ranks but
# retain all oriented red edges. An UNSAT attachment profile then excludes
# it at EVERY ordered triple. A SAT profile must still pass order search.
# If two blue 7-cliques overlap in 7-t vertices, the red graph between
# their two differences must have a perfect matching (Konig's theorem).
# In particular the 7 outgoing and 7 incoming neighbours of a saturated
# vertex admit 7 vertex-disjoint matched pairs, all closing red triangles.

def instance(t):
    P = IDPool()
    s = Solver(name="m22")
    add = s.add_clause
    R = [[0]*N for _ in V]
    O = [[0]*N for _ in V]
    for i,j in E:
        r = R[i][j] = R[j][i] = P.id()
        u = O[i][j] = P.id()
        v = O[j][i] = P.id()
        add([-u,-v]); add([-u,r]); add([-v,r]); add([-r,u,v])

    # Initially these are just names, NOT ordered host ranks.
    # Anchors A->B->C->A. Bag i = OUT(i+2) union IN(i+1).
    anchor = (0,1,2)
    classes = []
    groups = []
    nxt = 3
    for i,k in enumerate(t):
        common = list(range(nxt,nxt+6-k)); nxt += 6-k
        L = list(range(nxt,nxt+k)); nxt += k
        H = list(range(nxt,nxt+k)); nxt += k
        groups.extend((common,L,H))
        common.append(i)
        classes.extend((set(common+L),set(common+H)))
        groups[-3] = common[:-1]
    groups.append(list(range(nxt,N)))
    assert N-nxt == 4-sum(t)
    fixedblue = set()
    fixedred = set()
    def edge(i,j):
        return (i,j) if i<j else (j,i)
    for i in range(3):
        outgoing = classes[2*((i+1)%3)]
        incoming = classes[2*((i+2)%3)+1]
        assert len(outgoing)==len(incoming)==7 and outgoing.isdisjoint(incoming)
        for v in V:
            if v==i: continue
            if v in outgoing: add([O[i][v]]); fixedred.add(edge(v,i))
            elif v in incoming: add([O[v][i]]); fixedred.add(edge(v,i))
            else: add([-R[i][v]]); fixedblue.add(edge(v,i))
    for C in classes:
        for i,j in combinations(sorted(C),2):
            fixedblue.add((i,j)); add([-R[i][j]])
    assert not (fixedred & fixedblue)
    for a,b,c in tri:
        for i,j,k in permutations((a,b,c)):
            add([-O[i][j],-O[j][k],-O[i][k]])

    # Unary threshold counter retaining the final thresholds.
    def tally(bits,k):
        old = []
        for bit in bits:
            new = [P.id() for _ in range(min(k,len(old)+1))]
            for h,z in enumerate(new):
                a = old[h:h+1]
                b = old[h-1:h] if h else []
                if a: add([-a[0],z])
                add([-bit,z]+[-x for x in b])
                add([-z,bit]+a)
                if b: add([-z]+a+b)
            old = new
        return old
    for direction in (0,1):
        deficit = []
        for v in range(3,N):
            bits = [(O[v][u] if direction==0 else O[u][v]) for u in V if u!=v]
            q = tally(bits,8)
            add([-q[7]])
            deficit.extend(-x for x in q[:7])
        s.append_formula(CardEnc.atmost(deficit,4,vpool=P,encoding=EncType.seqcounter).clauses)

    # Symmetry only among indistinguishable UNRANKED outsiders. Symmetric
    # red adjacency, not directed labels, is the lexicographic key.
    for G in groups:
        for i,j in zip(G,G[1:]):
            equal = 0
            for v in V:
                if v in (i,j): continue
                a,b = R[i][v],R[j][v]
                pre = [-equal] if equal else []
                add(pre+[-a,b])
                z = P.id()
                add(pre+[-a,-b,z]); add(pre+[a,b,z])
                equal = z

    seen = set()
    def no_clique(q):
        q = tuple(sorted(q))
        if q in seen: return
        seen.add(q)
        es = list(combinations(q,2))
        if not any(e in fixedred for e in es):
            add([R[i][j] for i,j in es if (i,j) not in fixedblue])

    # Perfect matching constraints for each pair of full classes:
    # these are exactly all 8-set clauses on the union of the two.
    for C,B in combinations(classes,2):
        for q in combinations(sorted(C|B),8): no_clique(q)
    # Any outsider must hit each of the six fixed 7-cliques in red.
    for C in classes:
        for x in set(V)-C: no_clique(C|{x})
    return s,R,O,seen

def badsets(adj):
    # Enumerate exactly the independent 8-sets, using red-neighbour masks.
    out = []
    def visit(prefix,available,left):
        while available.bit_count() >= left:
            u = available & -available
            available ^= u
            v = u.bit_length()-1
            if left==1:
                out.append(prefix+(v,))
            else:
                visit(prefix+(v,),available & ~adj[v],left-1)
    visit((),(1<<N)-1,8)
    return out

def order_search(adj, oriented, seconds):
    # All linear orders on the named graph, no rotation or reflection
    # identification. In a valid ordering every directed red triangle
    # goes clockwise, and every red 4-cycle must NOT run clockwise in
    # either traversal. AP8 constraints are separated from actual orders.
    P = IDPool()
    s = Solver(name="m22")
    lt = {}
    for i,j in E:
        lt[i,j] = P.id(); lt[j,i] = -lt[i,j]
    for a,b,c in tri:
        s.add_clause([-lt[a,b],-lt[b,c],lt[a,c]])
        s.add_clause([lt[a,b],lt[b,c],-lt[a,c]])
        if adj[a]>>b&1 and adj[a]>>c&1 and adj[b]>>c&1:
            t = (a,b,c) if oriented[a]>>b&1 else (a,c,b)
            for k in range(3):
                x,y,z = t[k],t[(k+1)%3],t[(k+2)%3]
                s.add_clause([-lt[z,y],-lt[y,x]])
    for q in combinations(V,4):
        for tail in permutations(q[1:]):
            cyc = (q[0],)+tail
            if not all(adj[x]>>y&1 for x,y in zip(cyc,cyc[1:]+cyc[:1])): continue
            for k in range(4):
                z = cyc[k:]+cyc[:k]
                s.add_clause([-lt[x,y] for x,y in zip(z,z[1:])])
    count = 0
    limit = monotonic()+seconds
    ans = None
    while monotonic()<limit:
        s.conf_budget(3000)
        ans = s.solve_limited()
        if ans is False: break
        if ans is None: continue
        model = {x for x in s.get_model() if x>0}
        def holds(lit): return (abs(lit) in model)==(lit>0)
        order = sorted(V,key=lambda v:sum(holds(lt[x,v]) for x in V if v!=x))
        r = [[(adj[x]>>y)&1 for y in order] for x in order]
        rc = sum(r[a][b] and r[b][c] and r[c][d] and r[d][a]
                 for a,b,c,d in combinations(V,4))
        assert not rc
        bc = 0
        for a,b,c,d,e,f,g,h in combinations(V,8):
            if (r[a][h] or r[b][h] or r[b][g] or r[c][g] or
                r[c][f] or r[d][f] or r[d][e]): continue
            bc += 1
            if bc<=300:
                q = [order[x] for x in (a,b,c,d,e,f,g,h)]
                s.add_clause([-lt[x,y] for x,y in zip(q,q[1:])])
        if not bc:
            mask = sum(1<<j for j,(x,y) in enumerate(E) if r[x][y])
            print("COUNTEREXAMPLE lex pairs bit 0 first",hex(mask),
                  "MC4",rc,"/",comb(N,4),"standard AP8",bc,"/",comb(N,8),
                  "anchor ranks",[order.index(x)+1 for x in range(3)],flush=True)
            s.delete()
            return True,count
        count += 1
        ans = None
    s.delete()
    return ans,count

profiles = sorted((t for t in product(range(5),repeat=3) if sum(t)<=4),
                  key=lambda t:(max(t),sum(t),t))
assert len(profiles)==35
# No discarded physical ranks or roles: try all 35 ordered profiles.
status = {}
samples = []
for t in profiles:
    if monotonic()-start>222: break
    s,R,O,seen = instance(t)
    limit = min(start+224,monotonic()+3.8)
    cuts = 0
    ans = None
    while monotonic()<limit:
        s.conf_budget(2200)
        ans = s.solve_limited()
        if ans is False: break
        if ans is None: continue
        pos = set(x for x in s.get_model() if x>0)
        adj = [sum(1<<j for j in V if R[i][j] in pos) for i in V]
        orient = [sum(1<<j for j in V if O[i][j] in pos) for i in V]
        bad = badsets(adj)
        if not bad:
            assert sum(a.bit_count() for a in adj)//2 >= 171
            assert all(a.bit_count()<=14 for a in adj)
            assert all(orient[i].bit_count()<=7 for i in V)
            cns = [(adj[(i+1)%3]&adj[(i+2)%3]).bit_count() for i in range(3)]
            assert cns==[7-k for k in t]
            samples.append((t,adj,orient))
            break
        for q in bad:
            assert q not in seen
            s.add_clause([R[i][j] for i,j in combinations(q,2)])
            seen.add(q); cuts += 1
        ans = None
    s.delete()
    status[t] = "UNSAT" if ans is False else "graph" if ans is True else "UNKNOWN"
    print("profile",t,status[t],"lazy 8-set cuts",cuts,
          "elapsed",round(monotonic()-start,1),flush=True)

print("unranked relaxation census",dict(Counter(status.values())),
      "not started",35-len(status),flush=True)
for t,adj,orient in samples:
    if monotonic()-start>261: break
    left = max(1,len(samples))
    tm = min(9,max(1,(260-(monotonic()-start))/left))
    ans,norders = order_search(adj,orient,tm)
    print("order lifting, one graph for",t,"result",ans,
          "AP-containing orders cut",norders,
          "red edges",sum(a.bit_count() for a in adj)//2,flush=True)
    if ans is True: break
```
