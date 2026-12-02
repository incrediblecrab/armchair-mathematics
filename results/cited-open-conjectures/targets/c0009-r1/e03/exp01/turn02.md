```python
from itertools import combinations
from hashlib import sha256
from threading import Timer
from time import monotonic
from pysat.solvers import Solver

start = monotonic()

def instance(n):
    edges = list(combinations(range(n), 2))
    B = {e: k for k, e in enumerate(edges, 1)}
    C = []
    top = len(B)
    def fresh():
        nonlocal top
        top += 1
        return top
    def edge(i, j):
        return B[min(i, j), max(i, j)]

    # An increasing blue path has order at most four iff a potential
    # taking values 1,...,4 strictly increases on each forward blue edge.
    # T[i,k] means potential(i) >= k.
    T = {(i,k): fresh() for i in range(n) for k in (2,3,4)}
    for i in range(n):
        for k in (2,3):
            C.append([-T[i,k+1], T[i,k]])
    for (i,j), x in B.items():
        C.extend(([-x, T[j,2]], [-x, -T[i,4]]))
        for k in (2,3):
            C.append([-x, -T[i,k], T[j,k+1]])

    for i,j,k,l in combinations(range(n), 4):
        C.append([-B[i,j], -B[j,k], -B[k,l], -B[i,l]])

    # Factor the defining red path a,z,i,j,b,d,c, where
    # a < i < b < c < d < j < z in the chosen orientation.
    for order in (list(range(n)), list(reversed(range(n)))):
        def E(i,j):
            return edge(order[i], order[j])
        tail = {}
        for b in range(2,n):
            for j in range(b+3,n-1):
                y = tail[b,j] = fresh()
                for c,d in combinations(range(b+1,j),2):
                    C.append([E(b,d), E(c,d), y])
        for i in range(1,n):
            for j in range(i+4,n-1):
                x = fresh()
                for a in range(i):
                    for z in range(j+1,n):
                        C.append([E(a,z), E(i,z), x])
                for b in range(i+1,j-2):
                    C.append([-x, E(i,j), E(b,j), -tail[b,j]])
    return B, C, top

def verify_coloring(n, blue):
    def B(i,j):
        return (min(i,j),max(i,j)) in blue
    rank = []
    for j in range(n):
        rank.append(1+max((rank[i] for i in range(j) if B(i,j)),default=0))
    alt = (0,6,1,5,2,4,3)
    red = [0,0]
    for t in combinations(range(n),7):
        for orientation,w in enumerate((t,t[::-1])):
            red[orientation] += not any(B(w[u],w[v]) for u,v in zip(alt,alt[1:]))
    cycles = sum(B(i,j) and B(j,k) and B(k,l) and B(i,l)
                 for i,j,k,l in combinations(range(n),4))
    print("order",n,"actual ranks",rank,"direct/reflected/cycle",*red,cycles,flush=True)
    return max(rank), *red, cycles

# Positive control: the supplied order-20 coloring, independently enumerated.
U = ["000011","001111","111111","111111"]
V = ["111111","110111","001111","001111","000011","000001"]
W = ["1111","1111","1110","1110","1100","1100"]
loc = [(r,u) for r,s in enumerate((4,6,6,4)) for u in range(s)]
seed = set()
for i,j in combinations(range(20),2):
    r,u = loc[i]
    s,v = loc[j]
    if s-r == 1:
        blue = (U,V,W)[r][u][v] == "1"
    elif s-r == 3:
        blue = not any(U[u][p] == V[p][q] == W[q][v] == "1"
                       for p in range(6) for q in range(6))
    else:
        blue = s-r == 2
    if blue:
        seed.add((i,j))
assert verify_coloring(20,seed) == (4,0,0,0)
B,C,_ = instance(20)
with Solver(name="m22",bootstrap_with=C) as ctl:
    assert ctl.solve(assumptions=[x if e in seed else -x for e,x in B.items()])
print("order-20 fixed-color SAT control passed",flush=True)

# No size cases, descent bounds, span clauses, closing-edge normalization,
# or assumptions from the research log in this order-21 computation.
B,C,nv = instance(21)
dimacs = "p cnf %d %d\n" % (nv,len(C)) + "".join(
    " ".join(map(str,c))+" 0\n" for c in C)
print("order-21 CNF",nv,len(C),"sha256",sha256(dimacs.encode()).hexdigest(),flush=True)
with Solver(name="g4",bootstrap_with=C,with_proof=True) as sol:
    timer = Timer(205,sol.interrupt)
    timer.start()
    try:
        ans = sol.solve_limited(expect_interrupt=True)
    finally:
        timer.cancel()
        timer.join()
        sol.clear_interrupt()
    print("SAT status",ans,"conflicts",sol.accum_stats()["conflicts"],
          "elapsed",round(monotonic()-start,2),flush=True)
    if ans is True:
        pos = set(sol.get_model())
        blue = {e for e,x in B.items() if x in pos}
        print("blue edges",sorted(blue),flush=True)
        assert verify_coloring(21,blue) == (4,0,0,0)
    proof = sol.get_proof() if ans is False else None

if proof is not None:
    print("proof lines",len(proof),"sha256",
          sha256(("\n".join(proof)+"\n").encode()).hexdigest(),flush=True)
    # Check each addition by reverse unit propagation using a different solver.
    # Deletions can be ignored: retaining previously proved clauses is sound.
    checked = 0
    verified = False
    with Solver(name="m22",bootstrap_with=C) as checker:
        for line in proof:
            w = line.split()
            if not w or w[0] == "d":
                continue
            assert w[-1] == "0"
            clause = list(map(int,w[:-1]))
            consistent,_ = checker.propagate(assumptions=[-x for x in clause])
            if consistent:
                print("non-RUP addition after",checked,"checked:",clause,flush=True)
                break
            checked += 1
            if not clause or not checker.add_clause(clause,no_return=False):
                verified = True
                break
            if monotonic()-start > 284:
                print("proof-check time budget reached",flush=True)
                break
    print("RUP additions checked",checked,"derived contradiction",verified,
          "elapsed",round(monotonic()-start,2),flush=True)
```
