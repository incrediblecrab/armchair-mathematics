```python
import numpy as np
from itertools import combinations
from collections import Counter, deque
from pysat.solvers import Minisat22

v = np.arange(8)
L = np.array([0,6,0,6,0,6,0,0])
U = np.array([7,7,1,7,1,7,1,7])
links = [v[None,:] >= L[:,None], v[None,:] > v[:,None],
         v[None,:] > v[:,None], v[:,None] <= U[None,:]]
reach = links[0] @ links[1] @ links[2] @ links[3]
seed = np.zeros((40,40), bool)
for i,j in combinations(range(5), 2):
    A = links[i] if j == i+1 else ~reach if (i,j) == (0,4) else np.ones((8,8), bool)
    seed[8*i:8*i+8,8*j:8*j+8] = A
    seed[8*j:8*j+8,8*i:8*i+8] = A.T

def cert(B):
    D = np.triu(B.astype(np.int64), 1)
    red = np.triu(~B, 1)
    I = R = red.astype(np.int64)
    for _ in range(8):
        I, R = (red*(R[::-1].cumsum(axis=0)[::-1]-R),
                red*(I.cumsum(axis=1)-I))
    return int(I.sum()), int(R.sum()), int(((D@D@D@D)*D).sum())

def clauses(A, gap):
    core = [i for i in range(40) if i != gap]
    B = np.zeros((40,40), bool)
    B[np.ix_(core,core)] = A
    var = {i:j+1 for j,i in enumerate(core)}
    # All-red star: enumerate the two orientations outside-in, pruning by
    # the maximum red alternating length with the given first two vertices.
    F = [[0]*40 for _ in range(40)]
    G = [[0]*40 for _ in range(40)]
    for width in range(1,40):
        for l in range(40-width):
            r = l+width
            if not B[l,r]:
                F[l][r] = 1 + max([1]+[G[m][r] for m in range(l+1,r)])
                G[l][r] = 1 + max([1]+F[l][l+1:r])
    red = set()
    counts = [0,0]
    def walk(l,r,side,k,prefix,orientation):
        if k == 2:
            seq = prefix + ((r,l) if side else (l,r))
            at = seq.index(gap)  # Core is independently certified red-free.
            incident = tuple(sorted(var[seq[t]] for t in (at-1,at+1) if 0 <= t < 10))
            red.add(incident)
            counts[orientation] += 1
        elif side == 0:
            for m in range(l+1,r):
                if G[m][r] >= k-1:
                    walk(m,r,1,k-1,prefix+(l,),orientation)
        else:
            for m in range(l+1,r):
                if F[l][m] >= k-1:
                    walk(l,m,0,k-1,prefix+(r,),orientation)
    for l,r in combinations(range(40),2):
        for side,M in enumerate((F,G)):
            if M[l][r] >= 10:
                walk(l,r,side,10,(),side)
    assert cert(B) == (*counts,0)

    # After the new vertex, four cyclically increasing old vertices form
    # the rest of a blue perimeter iff their three consecutive edges are blue.
    cyc = list(range(gap,39)) + list(range(gap))
    D = np.triu(A[np.ix_(cyc,cyc)].astype(np.int64),1)
    paths = D@D@D
    blue = {tuple(sorted((-cyc[i]-1,-cyc[j]-1))) for i,j in zip(*paths.nonzero())}
    B[gap,core] = B[core,gap] = True
    assert cert(B) == (0,0,int(paths.sum()))
    return red,blue

def contradiction_length(cnf):
    # Independent UNSAT check: implications in both directions between
    # a literal and its negation. Return the shortest such round trip.
    adj = {s*i:set() for i in range(1,40) for s in (-1,1)}
    for c in cnf:
        a,b = c[0],c[-1]
        adj[-a].add(b)
        adj[-b].add(a)
    def distance(x):
        todo = deque([x])
        d = {x:0}
        while todo:
            u = todo.popleft()
            for w in adj[u]:
                if w not in d:
                    d[w] = d[u]+1
                    if w == -x:
                        return d[w]
                    todo.append(w)
    best = None
    for x in range(1,40):
        a,b = distance(x),distance(-x)
        if a is not None and b is not None:
            best = a+b if best is None else min(best,a+b)
    return best

assert cert(seed) == (1,1,0)
reps = [(0,1,4,7,35), (2,0,4,7,36), (4,0,4,7,36)]
total_sat = sat_cores = 0
for q,i,j,k,s in reps:
    w = [t for t in range(40) if t != q]
    order = w[i:j] + w[k:] + w[:i] + w[j:k]
    order = order[s:] + order[:s]
    A = seed[np.ix_(order,order)]
    assert cert(A) == (0,0,0)
    satgaps, direct, lengths = [], [], Counter()
    for gap in range(40):
        red,blue = clauses(A,gap)
        cnf = sorted(red | blue)
        units = {c[0] for c in red if len(c) == 1}
        if any(-a in units and -b in units for a,b in blue):
            direct.append(gap)
        length = contradiction_length(cnf)
        with Minisat22(bootstrap_with=cnf) as solver:
            sat = solver.solve()
            assert sat == (length is None)
            if not sat:
                lengths[length] += 1
                continue
            model = set(solver.get_model())
        core = [u for u in range(40) if u != gap]
        B = np.zeros((40,40),bool)
        B[np.ix_(core,core)] = A
        B[gap,core] = B[core,gap] = [u+1 in model for u in range(39)]
        result = cert(B)
        direct_C = sum(bool(B[a,b] and B[b,c] and B[c,d] and B[d,e] and B[a,e])
                       for a,b,c,d,e in combinations(range(40),5))
        assert result == (0,0,direct_C) == (0,0,0)
        satgaps.append(gap)
        print("WITNESS gap",gap,"ordered old labels",order,"certificate",result,
              "blue upper row masks (bit j means neighbor j)",
              [sum(1<<j for j in range(i+1,40) if B[i,j]) for i in range(40)],flush=True)
    total_sat += len(satgaps)
    sat_cores += bool(satgaps)
    print("rep",(q,i,j,k,s),"SAT gaps",satgaps,
          "gaps ruled out by two red units and one blue pair",len(direct),
          "shortest complementary-literal round-trip histogram",dict(sorted(lengths.items())),
          flush=True)
print("new cores extendible",sat_cores,"of",len(reps),"SAT gaps",total_sat,"of",40*len(reps))
```
