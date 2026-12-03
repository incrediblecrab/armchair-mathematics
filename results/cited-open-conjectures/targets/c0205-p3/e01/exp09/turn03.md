```python
from collections import defaultdict
from functools import lru_cache
from threading import Timer
from itertools import combinations
from time import monotonic
from pysat.card import CardEnc
from pysat.formula import IDPool
from pysat.solvers import Glucose4

def bits(x):
    while x:
        b = x & -x
        yield b.bit_length()-1
        x ^= b

@lru_cache(None)
def rail(m, step):
    inc = [sum(1 << j for j in range(i) if (j+step)%m == i) for i in range(m)]
    out = [sum(1 << j for j in range(i) if (i+step)%m == j) for i in range(m)]
    states = [(0,0,0)]
    for i in range(m):
        q = 1 << i
        states = ([(l|q,r,s) for l,r,s in states if not r & out[i]] +
                  [(l,r|q,s) for l,r,s in states if not l & inc[i]] +
                  [(l,r,s+1) for l,r,s in states if s < 2])
    return [[(l,r) for l,r,c in states if c == s] for s in range(3)]

def search(p,t,span,seconds):
    # A_i->A_(i+1), B_i->B_(i-1), A_i->B_i are fixed.
    # After removing those arcs the remaining adjacency matrix has all
    # row and column sums two: precisely two disjoint chord permutations.
    # Enumerate their UNION by SAT, invariant under translation by p.
    m,n = p*t,2*p*t
    Q = (1 << m)-1
    V = (1 << n)-1
    fixed = {(i,(i+1)%m) for i in range(m)}
    fixed |= {(m+i,m+(i-1)%m) for i in range(m)} | {(i,m+i) for i in range(m)}
    var = [[0]*n for _ in range(n)]
    ids,edges = {},defaultdict(list)
    for u in range(n):
        for v in range(n):
            d = (v-u)%m
            if u == v or (u,v) in fixed or min(d,m-d)>span:
                continue
            key = (u//m,u%p,v//m,d)
            a = ids.setdefault(key,len(ids)+1)
            var[u][v] = a
            edges[a].append((u,v))
    pool = IDPool(start_from=len(ids)+1)
    cnf = []
    for u in list(range(p))+list(range(m,m+p)):
        for row in (var[u],[v[u] for v in var]):
            xs = [a for a in row if a]
            assert len(xs) == len(set(xs))
            cnf.extend(CardEnc.equals(xs,2,vpool=pool).clauses)
    reverse = [a for (s,i,h,d),a in ids.items() if s==1 and h==0]
    cnf.extend(CardEnc.atleast(reverse,(3+t-1)//t,vpool=pool).clauses)

    @lru_cache(None)
    def rowmask(u,r):
        return sum(1 << (var[u][v]-1) for v in bits(r) if var[u][v])

    # witnesses[e] contains masks of chord orbits that must be ABSENT
    # after deleting the single representative e. Negative keys are matches.
    W = defaultdict(set)
    intact = set()
    A,B = rail(m,1),rail(m,-1)
    for s in range(3):
        for z in range(3-s):
            for l,r in A[s]:
                for x,y in B[z]:
                    L,R = l|(x<<m),r|(y<<m)
                    if not L or not R:
                        continue
                    f = l & y  # fixed matching arcs crossing L -> R
                    if f and (f & (f-1) or f.bit_length()>p):
                        continue
                    # A necessary crossing count from the prescribed degrees.
                    a = L.bit_count()-1+s+z
                    b = R.bit_count()-1+s+z
                    lb = max(l.bit_count()*max(0,4-a)+x.bit_count()*max(0,3-a),
                             r.bit_count()*max(0,3-b)+y.bit_count()*max(0,4-b))
                    if lb>=2:
                        continue
                    F = multi = rep = 0
                    for u in bits(L):
                        mask = rowmask(u,R)
                        multi |= F & mask
                        F |= mask
                        if u < p:
                            rep |= rowmask(u,y<<m)
                    if not f and lb==0:
                        intact.add(F)
                    if s+z != 2:
                        continue
                    if f:
                        W[-f.bit_length()].add(F)
                    else:
                        for k in bits(rep & ~multi):
                            W[k+1].add(F ^ (1 << k))

    cnf.extend([k+1 for k in bits(F)] for F in intact)
    mandatory = [-i-1 for i in range(p)]
    heavy = [a for (s,i,h,d),a in ids.items() if s==0 and h==1]
    sel = {}
    def obligation(g,e):
        if 0 in W[e]:
            return
        clause = [-e] if e>0 else []
        for F in sorted(W[e]):
            if F not in sel:
                v = pool.id()
                sel[F] = v
                for k in bits(F):
                    g.add_clause([-v,-k-1])
            clause.append(sel[F])
        g.add_clause(clause)

    def limited(g):
        timer = Timer(seconds,g.interrupt)
        timer.start()
        try:
            return g.solve_limited(expect_interrupt=True)
        finally:
            timer.cancel()
            timer.join()
            g.clear_interrupt()

    def active(g):
        return sum(1 << (a-1) for a in g.get_model() if 1<=a<=len(ids))

    def verify(on):
        E = set(fixed)
        for k in bits(on):
            E.update(edges[k+1])
        def witness(skip):
            adj = [0]*n
            rev = [0]*n
            for u,v in E:
                if (u,v)!=skip:
                    adj[u] |= 1<<v
                    rev[v] |= 1<<u
            for size in range(3):
                for S in combinations(range(n),size):
                    live = V ^ sum(1 << i for i in S)
                    start = live & -live
                    for graph in (adj,rev):
                        seen = front = start
                        while front:
                            q = 0
                            for u in bits(front):
                                q |= graph[u]
                            front = q & live & ~seen
                            seen |= front
                        if seen != live:
                            L = seen if graph is adj else live^seen
                            return list(bits(L)),S,list(bits(live^L))
        assert not witness(None)
        for u in range(n):
            assert (sum(y==u for x,y in E),sum(x==u for x,y in E)) == (
                (3,4) if u<m else (4,3))
        print("PASS p,t,span",p,t,span,"arcs",sorted(E),flush=True)
        for e in sorted(E):
            cert = witness(e)
            assert cert and [a for a in E if a[0] in cert[0] and a[1] in cert[2]]==[e]
            print("arc,L,S,R",e,*cert)
        raise SystemExit

    with Glucose4(bootstrap_with=cnf) as g:
        for e in mandatory:
            obligation(g,e)
        ok = limited(g)
        if ok is not True:
            return ("all matching critical", "UNSAT" if ok is False else "UNKNOWN")
        on = active(g)
        assert not any(not (on&F) for F in intact)
        assert all(any(not (on&F) for F in W[e]) for e in mandatory)
        chosen = [e for e in heavy if on & (1<<(e-1))]
        good = sum(any(not (on&F) for F in W[e]) for e in chosen)
        if good == len(chosen):
            verify(on)
        for e in heavy:
            obligation(g,e)
        ok = limited(g)
        if ok is True:
            verify(active(g))
        return ("all matching critical","SAT","first model critical switched reps",
                good,len(chosen),"all heavy critical","UNSAT" if ok is False else "UNKNOWN")

start = monotonic()
for p,t in [(1,4),(2,2),(4,1),(1,5),(5,1),(2,3),(3,2),(6,1),
            (2,4),(4,2),(3,3),(5,2),(3,4),(4,3),(6,2),(5,3),(7,1)]:
    if monotonic()-start > 240:
        print("stopping between complete scopes")
        break
    span = p*t//2  # all chord displacements
    print("p,t,span",p,t,span,search(p,t,span,6),flush=True)
```
