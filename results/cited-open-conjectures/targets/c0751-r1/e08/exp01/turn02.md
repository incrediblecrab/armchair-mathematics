```python
from collections import defaultdict
from itertools import product
from pysat.solvers import Solver

def A(k):
    return {-1: tuple(3*i-1 for i in range(-k,k+2)),
             0: tuple(2*i-1 for i in range(-3*k-2,3*k+4) if i != 1),
             1: tuple(3*i+1 for i in range(-k-1,k+1)), 2: (-1,)}

def groups(P,u):
    g = defaultdict(list)
    a,b,c = u
    for x,y,z in P:
        g[a*x+b*y+c*z].append((x,y,z))
    return list(g.values())

def experiment(k, solve):
    X = A(1)
    Z = {y:A(k)[1-y] for y in X}
    P = [(x,y,z) for y in X for x,z in product(X[y],Z[y])]
    q = max(Z[1])
    D = max(p[2] for p in P)-min(p[2] for p in P)
    B = 5*D+1
    assert q == 6*k+5 and D == 2*q
    def steep(s,z):
        return B,-s*B-(q-z),1
    def half(h):
        return 2*B,-h*B-(q+1),2

    # If the outer R column contains q, condition on the smallest occupied
    # height z in its opposing M column. Exactly one collision is then
    # possible, and its two endpoints are present by the branch conditions.
    for s,a,b in [(15,-11,4),(-16,11,-5)]:
        for z in Z[0]:
            allowed = [p for p in P if not (p[:2]==(a,0) and p[2]<z)]
            dup = [set(g) for g in groups(allowed,steep(s,z)) if len(g)>1]
            assert dup == [{(a,0,z),(b,1,q)}]

    # Otherwise q occurs in an inner R column only. Each half-step normal
    # has just two possible collisions, both involving the required height.
    for h in (-7,5):
        dup = {frozenset(g) for g in groups(P,half(h)) if len(g)>1}
        want = {frozenset(((l,-1,-1),(l+h,1,q))) for l in X[-1] if l+h in X[1]}
        assert dup == want and len(dup)==2
    if not solve:
        return

    # Independent witness-driven SAT run: start with only the shadows and
    # even cardinality. No linear displacement equations or symmetry imposed.
    ix = {p:i for i,p in enumerate(P,1)}
    top = len(P)
    def fresh():
        nonlocal top
        top += 1
        return top

    with Solver() as sat:
        def even(v):
            if not v:
                return
            t = v[0]
            for a in v[1:]:
                w = fresh()
                for cl in [[t,a,-w],[-t,-a,-w],[t,-a,w],[-t,a,w]]:
                    sat.add_clause(cl)
                t = w
            sat.add_clause([-t])

        for y in X:
            for x in X[y]:
                sat.add_clause([ix[x,y,z] for z in Z[y]])
            for z in Z[y]:
                sat.add_clause([ix[x,y,z] for x in X[y]])
        even(list(ix.values()))

        S = set(P)
        used = set()
        log = []
        while True:
            if (4,1,q) in S:
                z = min(z for x,y,z in S if (x,y)==(-11,0))
                u = steep(15,z)
            elif (-5,1,q) in S:
                z = min(z for x,y,z in S if (x,y)==(11,0))
                u = steep(-16,z)
            else:
                u = half(-7 if (-2,1,q) in S else 5)
            assert u not in used
            used.add(u)
            m = len(groups(S,u))
            assert m == len(S)-1 and m%2
            log.append((u,len(S),m))

            # For this normal every level has at most two possible points.
            # Thus m_S(u) = |S| - number of doubly occupied levels, exactly.
            pairs = []
            for g in groups(P,u):
                assert len(g)<=2
                if len(g)==2:
                    a,b = map(ix.__getitem__,g)
                    w = fresh()
                    for cl in [[-w,a],[-w,b],[w,-a,-b]]:
                        sat.add_clause(cl)
                    pairs.append(w)
            even(pairs)
            if not sat.solve():
                break
            pos = {v for v in sat.get_model() if v>0}
            S = {p for p in P if ix[p] in pos}
        print("k, witness cuts, final status:", k,len(log),"UNSAT")
        if k==1:
            print("k=1 (normal, N, m) in cut order:",log)

for k in range(1,17):
    experiment(k,k<=4)
print("Unique-collision branch certificates verified for every k from 1 through 16.")
```
