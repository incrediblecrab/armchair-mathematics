```python
from collections import Counter
from itertools import combinations
from threading import Timer
from time import monotonic

import numpy as np
from pysat.card import CardEnc, EncType
from pysat.formula import IDPool
from pysat.solvers import Solver

def bits(m):
    while m:
        b = m & -m
        yield b.bit_length()-1
        m ^= b

def trans(R):
    C = [0]*len(R)
    for i,r in enumerate(R):
        for j in bits(r):
            C[j] |= 1 << i
    return C

def timed(s, deadline, budget):
    left = deadline-monotonic()
    if left <= 0:
        return None
    t = Timer(left,s.interrupt)
    t.daemon = True
    s.conf_budget(budget)
    t.start()
    try:
        return s.solve_limited(expect_interrupt=True)
    finally:
        t.cancel()
        t.join()
        s.clear_interrupt()

def lex_le(s,pool,A,B):
    prev = None
    for a,b in zip(A,B):
        pre = [] if prev is None else [-prev]
        s.add_clause(pre+[-a,b])
        eq = pool.id()
        s.add_clause(pre+[a,b,eq])
        s.add_clause(pre+[-a,-b,eq])
        prev = eq

def syn(h,l):
    # No high-high edges; the low-low edges are the identity matching.
    # Each low endpoint chooses an arbitrary triple of high neighbors.
    # All H-edges are automatically essential once expansion holds.
    n = h+l
    d = l-h
    P = IDPool()
    s = Solver(name='g4')
    def card(v,k,atleast=True,cond=None):
        fn = CardEnc.atleast if atleast else CardEnc.atmost
        f = fn(lits=v,bound=k,vpool=P,encoding=EncType.seqcounter)
        for cl in f.clauses:
            s.add_clause(cl if cond is None else [-cond]+cl)
    A = [[P.id() for j in range(h)] for i in range(l)]
    B = [[P.id() for j in range(h)] for i in range(l)]
    for M in (A,B):
        for row in M:
            card(row,3)
            card(row,3,False)
        for j in range(h):
            card([row[j] for row in M],5)
        for j in range(h):
            s.add_clause([M[0][j] if j<3 else -M[0][j]])
    # At least d low rows must be paired to nonedges to avoid (3,3).
    # Simultaneously permuting low rows and columns preserves the identity
    # matching, so these rows can be taken to be the first d.
    for i in range(1,l-1):
        if i+1 != d:
            lex_le(s,P,A[i]+B[i],A[i+1]+B[i+1])
    # Permute high vertices independently within the two fixed triples
    # and their complements.
    for M in (A,B):
        for j in range(h-1):
            if j != 2:
                lex_le(s,P,[row[j] for row in M],[row[j+1] for row in M])
    # Do NOT order rows and columns doubly unless the same bit order is
    # used in both directions. Here row-major A[i]+B[i] is such an order:
    # each allowed column swap acts in only A or only B.
    incidence = {}
    for i in range(l):
        for j in range(h):
            incidence[h+i,j] = A[i][j]
            incidence[j,h+i] = B[i][j]
    more = P.id()
    for x in range(d):
        for y in range(h):
            if x==0 and y>=3:
                continue
            # For each present x->y, x unpaired on H must have a witness
            # rectangle with BOTH sides nonsingleton: y has degree >=5
            # and the singleton-row witness would require pairing x on H.
            g = P.id()
            s.add_clause(([] if x==0 else [-more])+[-A[x][y],g])
            U = [P.id() for _ in range(n)]
            V = [P.id() for _ in range(n)]
            s.add_clause([-g,U[h+x]])
            s.add_clause([-g,V[y]])
            card(U,2,cond=g)
            card(V,2,cond=g)
            card(U+V,n-2,cond=g)
            for i in range(l):
                s.add_clause([-U[h+i],-V[h+i]])
            for (i,j),e in incidence.items():
                if (i,j) != (h+x,y):
                    s.add_clause([-U[i],-V[j],-e])
    return s,A,B,incidence,more

pcache = {}
def neighbors(R):
    n = len(R)
    L = 1 << n
    if n not in pcache:
        pcache[n] = np.fromiter((i.bit_count() for i in range(L)),np.int16)
    pc = pcache[n]
    U = np.zeros(L,dtype=np.int32)
    for i,r in enumerate(R):
        b = 1 << i
        U[b:2*b] = U[:b] | r
    return pc,U,(pc>=1)&(pc<=n-3)

def bijection(R,pc,U,dom,deadline):
    n = len(R)
    C = trans(R)
    F = (1 << n)-1
    W = {(i,j):[] for i,r in enumerate(R) for j in bits(r)}
    for z in np.flatnonzero(dom & (pc[U]==pc+3) & (pc>1) & (pc<n-3)):
        X = int(z)
        N = int(U[z])
        for j in bits(N):
            t = C[j]&X
            if t and t & (t-1)==0:
                W[t.bit_length()-1,j].append((X,(F^N)|(1<<j)))
    v = lambda i,j: 1+i*n+j
    top = n*n
    with Solver(name='g4') as s:
        for i in range(n):
            for vs in ([v(i,j) for j in range(n)],[v(j,i) for j in range(n)]):
                s.add_clause(vs)
                for a,b in combinations(vs,2):
                    s.add_clause([-a,-b])
        for (i,j),ws in W.items():
            lowr = R[i].bit_count()==4
            lowc = C[j].bit_count()==4
            if lowr and lowc:
                s.add_clause([-v(i,j)])
            opts = {v(i,j)}
            if lowr:
                opts.update(v(i,b) for b in bits(R[i]))
            if lowc:
                opts.update(v(a,j) for a in bits(C[j]))
            for X,Y in ws:
                top += 1
                opts.add(top)
                for a in bits(X):
                    s.add_clause([-top]+[v(a,b) for b in bits(F^Y)])
            s.add_clause(sorted(opts))
        z = timed(s,deadline,18000)
        if z is not True:
            return z,None
        m = set(s.get_model())
        return True,[next(j for j in range(n) if v(i,j) in m) for i in range(n)]

def audit(R,p):
    n = len(p)
    F = (1<<n)-1
    A = [sum(1<<j for j in range(n) if i!=j and R[i]&(1<<p[j])) for i in range(n)]
    B = trans(A)
    deg = [(B[i].bit_count(),A[i].bit_count()) for i in range(n)]
    assert (3,3) not in deg
    def reach(M,x,alive):
        seen = front = 1<<x
        while front:
            u = 0
            for i in bits(front):
                u |= M[i]
            front = u & alive & ~seen
            seen |= front
        return seen
    dels = [sum(1<<i for i in T) for k in range(3) for T in combinations(range(n),k)]
    for S in dels:
        alive = F^S
        x = next(bits(alive))
        assert reach(A,x,alive)==reach(B,x,alive)==alive
    arcs = [(x,y) for x,r in enumerate(A) for y in bits(r)]
    cuts = []
    for x,y in arcs:
        A[x] ^= 1<<y
        for S in dels:
            if S&((1<<x)|(1<<y)):
                continue
            X = reach(A,x,F^S)
            if not X&(1<<y):
                break
        else:
            raise AssertionError(("noncritical",x,y))
        A[x] |= 1<<y
        Y = F^(X|S)
        assert [(a,b) for a in bits(X) for b in bits(A[a]&Y)]==[(x,y)]
        cuts.append((x,y,S,X))
    print("COUNTEREXAMPLE row masks",R,"p",p,"arcs",arcs,"(in,out)",deg,
          "deletion sets",len(dels),"cuts (tail,head,S mask,X mask)",cuts,flush=True)

def experiment(h,l,seconds):
    deadline = monotonic()+seconds
    n = h+l
    d = l-h
    F = (1<<n)-1
    s,A,B,E,more = syn(h,l)
    stats = Counter()
    try:
        ans = timed(s,min(deadline,monotonic()+3),10000)
        if ans is False:
            return "UNSAT even for one nonedge-paired low row",stats
        stats["one-row relaxation SAT" if ans else "one-row relaxation UNKNOWN"] += 1
        s.add_clause([more])
        while monotonic()<deadline:
            ans = timed(s,deadline,150000)
            if ans is False:
                return "UNSAT after full necessary row screen and recorded blockers",stats
            if ans is None:
                return "UNKNOWN",stats
            model = set(s.get_model())
            R = [0]*h+[1<<(h+i) for i in range(l)]
            for (i,j),v in E.items():
                if v in model:
                    R[i] |= 1<<j
            pc,U,dom = neighbors(R)
            fail = np.flatnonzero(dom & (pc[U]<pc+3))
            if len(fail):
                stats["nonexpanding proposals"] += 1
                # Every expanding graph must hit each of these empty rectangles.
                for z in fail[:48]:
                    X = int(z)
                    Y = F^int(U[z])
                    cl = [E[i,j] for i in bits(X) for j in bits(Y) if (i,j) in E]
                    s.add_clause(cl)
                continue
            stats["expanding bases"] += 1
            ok,p = bijection(R,pc,U,dom,deadline)
            if ok is True:
                audit(R,p)
                return "COUNTEREXAMPLE",stats
            if ok is None:
                return "UNKNOWN bijection",stats
            stats["bijection UNSAT"] += 1
            s.add_clause([-v for v in E.values() if v in model])
        return "UNKNOWN",stats
    finally:
        s.delete()

for h in (4,5,6):
    for n in range(10,17):
        l = n-h
        # A high side has h vertices of degree at least 5 and 3*l edges.
        # Its neighborhood has size l, so expansion also requires l>=h+3.
        if l<h+3 or 3*l<5*h:
            print((h,l),"impossible by expansion or degree sum")
            continue
        result,stats = experiment(h,l,12 if h==4 else 26)
        print((h,l),"nonedge-paired low rows required",l-h,result,dict(stats),flush=True)
        if result=="COUNTEREXAMPLE":
            raise SystemExit
```
