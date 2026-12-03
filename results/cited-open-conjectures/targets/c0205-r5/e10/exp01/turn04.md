```python
from itertools import combinations, permutations, product
from collections import Counter, defaultdict
from time import monotonic
from pysat.solvers import Solver
from pysat.formula import IDPool
from pysat.card import CardEnc, EncType

# Last unfinished skeleton: |X|=5, |Y|=6, p=0, X->Y a 3-matching.
# Split by actual terminal-set orbits rather than giving the undivided
# SAT instance another time limit.
V = tuple(range(11))
X, Y = V[:5], V[5:]
M = {(0,5), (1,6), (2,7)}
G = [tuple(s) + tuple(t) + tuple(5+i for i in s) + tuple(w)
     for s,t,w in product(permutations(range(3)), permutations((3,4)),
                          permutations((8,9,10)))]
assert len(G) == 72 and all({(g[u],g[v]) for u,v in M} == M for g in G)

def bits(s):
    return sum(1 << i for i in s)

def word(ab):
    a,b = ab
    return tuple(z for i in V for z in ((a>>i)&1, (b>>i)&1))

triples = [bits(t) for t in combinations(V,3)]
image = {t: [bits(g[i] for i in V if t>>i&1) for g in G] for t in triples}
unseen = set(product(triples, repeat=2))
orbits = defaultdict(list)
while unseen:
    a,b = next(iter(unseen))
    orb = set(zip(image[a], image[b]))
    unseen.difference_update(orb)
    rep = min(orb, key=word)
    orbits[((a & bits(X)).bit_count(), (b & bits(Y)).bit_count())].append(rep)
print("Terminal-set orbits by (|A intersect X|,|B intersect Y|):",
      sorted((k,len(v)) for k,v in orbits.items()), flush=True)

def reach(rows, root, live):
    seen = {root}
    todo = [root]
    while todo:
        for v in (rows[todo.pop()] & live) - seen:
            seen.add(v)
            todo.append(v)
    return seen

def certify(rows, aa, bb):
    n = len(rows)
    A = [i for i in V if aa>>i&1]
    B = [i for i in V if bb>>i&1]
    D = [{j+c*n for j in r} for c in range(2) for r in rows]
    for c in range(2):
        for a,b in zip(A,B):
            D[c*n+b].add((1-c)*n+a)
    N = set(range(2*n))
    ds = [set(s) for k in range(3) for s in combinations(sorted(N),k)]
    degrees = [(sum(v in r for r in D),len(D[v])) for v in sorted(N)]
    assert all(min(d)>=3 and d!=(3,3) for d in degrees)
    for S in ds:
        L = N-S
        assert all(reach(D,u,L)==L for u in L)
    cuts = {}
    for u in sorted(N):
        for v in sorted(D[u]):
            D[u].remove(v)
            for S in ds:
                if u in S or v in S: continue
                P = reach(D,u,N-S)
                if v not in P:
                    cuts[u,v] = (sorted(P),sorted(S))
                    break
            D[u].add(v)
            assert (u,v) in cuts
    print("HIT: W rows", [sorted(r) for r in rows], "A,B",A,B,
          "double rows",[sorted(r) for r in D],"degrees (in,out)",degrees,
          "strong deletion sets",len(ds),"arc:(P,S)",cuts,flush=True)

def instance(i,j):
    pool = IDPool()
    var = pool.id
    F = []
    add = F.append
    def am(ls,k):
        ls = list(ls)
        if k<0: add([])
        elif k<len(ls):
            F.extend(CardEnc.atmost(ls,k,vpool=pool,encoding=EncType.seqcounter).clauses)
    def al(ls,k):
        ls = list(ls)
        if k>len(ls): add([])
        elif k>0:
            for c in combinations(ls,len(ls)-k+1): add(list(c))
    E = {(u,v):var() for u in V for v in V if u!=v and
         (u not in X or v not in Y or (u,v) in M)}
    H = {(u,v):e for (u,v),e in E.items() if u in Y and v in X}
    for uv in M: add([E[uv]])
    A,B = [var() for _ in V],[var() for _ in V]
    for ls,k in (([A[u] for u in X],i),([A[u] for u in Y],3-i),
                 ([B[u] for u in Y],j),([B[u] for u in X],3-j)):
        am(ls,k); al(ls,k)
    for u in V:
        for ls,low in (([B[u]]+[e for (v,w),e in E.items() if v==u],u in X),
                       ([A[u]]+[e for (v,w),e in E.items() if w==u],u in Y)):
            al(ls,3 if low else 4)
            if low: am(ls,3)
    am(H.values(),10)
    am([-e for e in H.values()],len(H)-(12-i-j))
    for u,w in combinations(Y,2):
        for v,t in combinations(X,2):
            add([-H[u,v],-H[u,t],-H[w,v],-H[w,t]])

    for g in G:
        if sum(u!=g[u] for u in V) not in (2,4): continue
        left = [z for u in V for z in (A[u],B[u])]+list(E.values())
        right = [z for u in V for z in (A[g[u]],B[g[u]])]+[E[g[u],g[v]] for u,v in E]
        pre = []
        for l,r in zip(left,right):
            if l==r: continue
            add(pre+[-l,r])
            eq = var()
            add(pre+[l,r,eq]); add(pre+[-l,-r,eq])
            pre = [-eq]

    W = {}
    for (u,v),e in H.items():
        P,Q,cost = ([var() for _ in V] for _ in range(3))
        o,inc = var(),var()
        add([-e,o,inc]); add([-o,-inc]); add([-o,e]); add([-inc,e])
        add([-e,P[u]]); add([-e,Q[v]])
        add([-o]+[P[t] for t in V if t!=u])
        add([-inc]+[Q[t] for t in V if t!=v])
        for t in V:
            add([-P[t],e]); add([-Q[t],e]); add([-P[t],-Q[t]])
            add([-e,P[t],Q[t],cost[t]])
            add([-o,-B[t],-P[t],cost[t]])
            add([-inc,-A[t],-Q[t],cost[t]])
        am(cost,2)
        for (s,t),f in E.items():
            if f!=e and s!=v and t!=u: add([-P[s],-Q[t],-f])
        W[u,v] = P,Q,o,inc
    for ((u,v),(P,Q,o,inc)),((s,t),(PP,QQ,oo,ii)) in combinations(W.items(),2):
        if u==s:
            add([-o,-oo])
            for w in V: add([-Q[w],-QQ[w]])
        if v==t:
            add([-inc,-ii])
            for w in V: add([-P[w],-PP[w]])

    for k in (1,2):
        for S in combinations(V,k):
            live = tuple(u for u in V if u not in S)
            for m in range(1,(1<<len(live))-1):
                U = {u for l,u in enumerate(live) if m>>l&1}
                T = set(live)-U
                if any(u in U and v in T for u,v in M): continue
                cl = [E[u,v] for u in sorted(U) for v in sorted(T) if (u,v) in E]
                if k==1: add(cl)
                else:
                    add(cl+[B[u] for u in sorted(U)])
                    add(cl+[A[v] for v in sorted(T)])
    return Solver(name='cadical195',bootstrap_with=F), A,B,E

def run():
    start = monotonic()
    counts = Counter()
    todo = []
    solvers = {}
    try:
        for (i,j),reps in sorted(orbits.items()):
            # Let h count internal Y->X arcs. Sum the Y outdegrees to get
            # h >= 12-i-j. The internal heavy forest gives h <= 10.
            # When i*j>0, each heavy B terminal can be re-paired to a
            # heavy A terminal and vice versa. The private interface cut
            # then reserves that terminal's mate-containing shore. By
            # Lemma 2.1 at most one internal arc can use each unreserved
            # slot, hence h <= 11-i-j.
            if 12-i-j > (11-i-j if i*j else 10):
                counts['bound'] += len(reps)
                continue
            solver,A,B,E = instance(i,j)
            solvers[i,j] = solver,A,B,E
            for aa,bb in sorted(reps,key=word):
                ass = [t if m>>u&1 else -t for ls,m in ((A,aa),(B,bb)) for u,t in enumerate(ls)]
                todo.append(((i,j),aa,bb,ass))
        print("Excluded by bounds",counts['bound'],"SAT orbits",len(todo),flush=True)
        budget = 3000
        while todo and monotonic()-start < 275:
            pending = []
            for ix,(ij,aa,bb,ass) in enumerate(todo):
                if monotonic()-start >= 275:
                    pending.extend(todo[ix:])
                    break
                solver,A,B,E = solvers[ij]
                solver.conf_budget(budget)
                res = solver.solve_limited(assumptions=ass)
                if res is None:
                    pending.append((ij,aa,bb,ass))
                elif not res:
                    counts[ij] += 1
                else:
                    tr = {l for l in solver.get_model() if l>0}
                    rows = [{v for (u,v),f in E.items() if u==s and f in tr} for s in V]
                    certify(rows,aa,bb)
                    return
            todo = pending
            print("budget",budget,"UNSAT",{ij:counts[ij] for ij in solvers},
                  "pending",len(todo),"seconds",round(monotonic()-start,2),flush=True)
            budget = min(2*budget,30000)
        if todo:
            print("UNKNOWN terminal representatives (i,j), A mask, B mask:",
                  [(ij,a,b) for ij,a,b,_ in todo],flush=True)
        else:
            assert sum(counts.values())==sum(map(len,orbits.values()))
            print("Last skeleton completely excluded.",flush=True)
    finally:
        for solver,*_ in solvers.values(): solver.delete()
run()
```
