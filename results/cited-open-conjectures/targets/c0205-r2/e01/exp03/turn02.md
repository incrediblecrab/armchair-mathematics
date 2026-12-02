```python
# Independent audit of the same rings using only the definitions:
# no forest theorem, degree-profile pruning, or partition-witness SAT variables.
from itertools import permutations, combinations
from collections import deque
from threading import Timer
from time import monotonic
from pysat.solvers import Minisat22

def wirings(b):
    labels = range(b)
    G = [g for g in permutations(labels) if max(g[:3]) == 2]
    seen = set()
    for w in permutations(labels, 3):
        if w in seen:
            continue
        yield w
        for g in G:
            t = [None]*3
            for i,j in enumerate(w):
                t[g[i]] = g[j]
            seen.add(tuple(t))

def deletion_masks(n):
    return [sum(1 << v for v in s) for k in (0,1,2)
            for s in combinations(range(n), k)]

def reach(rows, live, root):
    seen = todo = 1 << root
    while todo:
        bit = todo & -todo
        new = rows[bit.bit_length()-1] & live & ~seen
        todo = (todo ^ bit) | new
        seen |= new
    return seen

def adjacency(n, edges):
    f,r = [0]*n,[0]*n
    for i,j,_ in edges:
        assert i != j and not f[i] & (1<<j)
        f[i] |= 1<<j
        r[j] |= 1<<i
    return f,r

def connectivity_cuts(f,r,allowed,ss):
    full = (1<<len(f))-1
    cuts = set()
    for s in ss:
        live = full ^ s
        root = (live & -live).bit_length()-1
        for backwards,rows in enumerate((f,r)):
            a = reach(rows,live,root)
            if a == live:
                continue
            d = live ^ a
            if backwards:
                a,d = d,a
            c = frozenset(h for i,j,h in allowed if (a>>i)&(d>>j)&1)
            assert 0 not in c
            cuts.add(c)
    return cuts

def bypass_clause(n,edges,x,y,e):
    # Three unit augmentations in the vertex-split network for (D-xy).
    # If successful, the positive-flow graph itself certifies three bypasses.
    s,t = 2*x+1,2*y
    residual = [set() for _ in range(2*n)]
    numbers = []
    for v in range(n):
        if v != x and v != y:
            residual[2*v].add(2*v+1)
    for i,j,h in edges:
        if j==x or i==y or (i,j)==(x,y):
            continue
        u,v = 2*i+1,2*j
        residual[u].add(v)
        numbers.append((u,v,h))
    for _ in range(3):
        prev = {s:s}
        queue = deque([s])
        while queue and t not in prev:
            u = queue.popleft()
            for v in residual[u]:
                if v not in prev:
                    prev[v] = u
                    queue.append(v)
        if t not in prev:
            return None
        v = t
        while v != s:
            u = prev[v]
            residual[u].remove(v)
            residual[v].add(u)
            v = u
    return frozenset({-e} | {-h for u,v,h in numbers if h and v not in residual[u]})

def certify(b,w,internal,edges):
    n = 3*b
    ss = deletion_masks(n)
    f,r = adjacency(n,edges)
    assert not connectivity_cuts(f,r,edges,ss)
    deg = [(r[i].bit_count(),f[i].bit_count()) for i in range(n)]
    assert (3,3) not in deg
    full = (1<<n)-1
    witnesses = []
    for i,j,_ in edges:
        f[i] ^= 1<<j
        for s in ss:
            if ((s>>i)|(s>>j))&1:
                continue
            u = reach(f,full^s,i)
            if not (u>>j)&1:
                wside = full ^ (s|u)
                assert [(a,d) for a,d,_ in edges if (u>>a)&(wside>>d)&1] == [(i,j)]
                if i < b:
                    witnesses.append((i,j,s,u))
                break
        else:
            raise AssertionError(("noncritical",i,j))
        f[i] |= 1<<j
    print("CERTIFIED",b,w,internal,"degrees(in,out)",deg,
          "strong deletion sets",len(ss),"critical arcs",len(edges),
          "rotational witnesses (i,j,S_mask,U_mask)",witnesses,flush=True)

def setup(b,w):
    V = range(b)
    A = {ij:h for h,ij in enumerate(permutations(V,2),1)}
    clauses = []
    P,Q = set(w),set(range(3))
    # Every nonempty local U needs three distinct external neighbors in
    # either direction: deleting at most two cannot isolate U.
    for size in range(1,b+1):
        for U in combinations(V,size):
            outside = set(V)-set(U)
            for backwards,ports in enumerate((Q,P)):
                need = 3-len(ports.intersection(U))
                if need > 0:
                    for rem in combinations(outside,min(len(outside),need-1)):
                        clauses.append([A[j,i] if backwards else A[i,j]
                                        for i in U for j in outside-set(rem)])
    # At every vertex choose a side whose degree is at least four.
    for i in V:
        choose = 1 + len(A) + i
        for sgn,L,base in [(choose,[A[i,j] for j in V if i!=j],int(i in Q)),
                           (-choose,[A[j,i] for j in V if i!=j],int(i in P))]:
            for c in combinations(L,len(L)-(4-base)+1):
                clauses.append([sgn,*c])
    # Seed with all triples of internally disjoint bypasses inside one block.
    for (x,y),e in A.items():
        others = [v for v in V if v not in (x,y)]
        for k in range(3,len(others)+1):
            for seq in permutations(others,k):
                for i,j in combinations(range(1,k),2):
                    if seq[0]<seq[i]<seq[j]:
                        c = [-e]
                        for p in (seq[:i],seq[i:j],seq[j:]):
                            c.extend(-A[a,d] for a,d in zip((x,)+p,p+(y,)))
                        clauses.append(c)
    allowed = [(g*b+i,g*b+j,a) for g in range(3) for (i,j),a in A.items()]
    allowed += [(g*b+i,((g+1)%3)*b+j,0) for g in range(3) for i,j in enumerate(w)]
    return A,clauses,allowed

def audit(b,w,deadline):
    n = 3*b
    A,clauses,allowed = setup(b,w)
    ss = deletion_masks(n)
    # Share learned clauses under bijections preserving the wiring, including
    # reversal together with negation of the block index.
    W = set(enumerate(w))
    syms = []
    for g in permutations(range(b)):
        for rev in (False,True):
            def image(i,j):
                return (g[j],g[i]) if rev else (g[i],g[j])
            if {image(i,j) for i,j in W} == W:
                syms.append([0]+[A[image(i,j)] for i,j in A])
    models = 0
    learned = set()
    positives = 0
    with Minisat22(bootstrap_with=clauses) as sol:
        timer = Timer(max(.001,deadline-monotonic()),sol.interrupt)
        timer.start()
        try:
            while monotonic()<deadline:
                status = sol.solve_limited(expect_interrupt=True)
                if status is None:
                    break
                if status is False:
                    return ("UNSAT",models,positives,len(learned)-positives)
                models += 1
                m = set(sol.get_model())
                edges = [e for e in allowed if not e[2] or e[2] in m]
                f,r = adjacency(n,edges)
                cuts = connectivity_cuts(f,r,allowed,ss)
                for (i,j),h in A.items():
                    if h in m and f[i].bit_count()>3 and r[j].bit_count()>3:
                        c = bypass_clause(n,edges,i,j,h)
                        if c is not None:
                            cuts.add(c)
                if not cuts:
                    certify(b,w,[e for e,h in A.items() if h in m],edges)
                    return ("SAT",models)
                for c in cuts:
                    assert all(l not in m for l in c)
                    for g in syms:
                        t = frozenset(g[l] if l>0 else -g[-l] for l in c)
                        if t not in learned:
                            learned.add(t)
                            positives += int(all(l>0 for l in t))
                            sol.add_clause(list(t))
        finally:
            timer.cancel()
            timer.join()
    return ("TIMEOUT",models,positives,len(learned)-positives)

start = monotonic()
jobs = [(b,w) for b in (5,6,7) for w in wirings(b)]
weights = {5:0.2,6:1,7:4}
print("Forest-free audit; columns: status, tested models, positive cuts, bypass cuts",flush=True)
for idx,(b,w) in enumerate(jobs):
    now = monotonic()
    weight = weights[b]/sum(weights[k] for k,_ in jobs[idx:])
    result = audit(b,w,now+max(.01,(start+275-now)*weight))
    print(b,w,*result,flush=True)
    if result[0]=="SAT":
        break
```
