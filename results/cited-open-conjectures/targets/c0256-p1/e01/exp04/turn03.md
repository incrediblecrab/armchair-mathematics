```python
from itertools import combinations, combinations_with_replacement
from time import monotonic
from random import Random
from pysat.card import CardEnc, EncType
from pysat.formula import IDPool
from pysat.solvers import Solver

# Unaligned endpoints: one variable per actual group element, not per block.
def search(B, H, runs, cap, antipodal, seconds):
    N = B*H
    M = N//2
    target = 5*N//8 + 1
    mask = (1 << N)-1
    pool = IDPool(start_from=N+1)
    rng = Random(112358)
    start = monotonic()
    key = (B,H,runs,cap,antipodal)
    def back(A,z):
        return (A >> z) | ((A << (N-z)) & mask)
    def bits(A):
        while A:
            q = A & -A
            yield q.bit_length()-1
            A -= q
    def support(x,y,z,m):
        return [x,y,(x+y)%m,z,(x+z)%m,(y+z)%m,(x+y+z)%m]
    with Solver(name='cadical195') as s:
        def limit(xs,k):
            if k < len(xs):
                enc = EncType.seqcounter if k <= 3 else EncType.cardnetwrk
                s.append_formula(CardEnc.atmost(xs,bound=k,vpool=pool,encoding=enc).clauses)
        V = list(range(1,N+1))
        s.add_clause([-1])
        limit([-v for v in V], N-target)
        # Proposition 2 is applied only as a necessary condition on a
        # putative strict improvement. No inductive lower bound on odds.
        limit(V[1::2], (N-1)//3)
        if antipodal:
            s.add_clause([M+1])

        full, present, partial = [], [], []
        for r in range(B):
            row = V[r::B]
            f,p,e = (pool.id() for _ in range(3))
            full.append(f); present.append(p); partial.append(e)
            for x in row:
                s.add_clause([-f,x]); s.add_clause([-x,p])
            s.add_clause([f]+[-x for x in row])
            s.add_clause([-p]+row)
            s.add_clause([-p,f,e])
            rises = []
            for j,b in enumerate(row):
                t = pool.id()
                s.add_clause([row[j-1],-b,t])
                rises.append(t)
            limit(rises,runs)
        limit(partial,cap)

        # A shift Bs loses <= runs*cap*dist(s,0) points. A sum-free
        # link has size <= N/2, by translating it by any of its members.
        for j in range(1,H):
            if runs*cap*min(j,H-j) < target-M:
                s.add_clause([-(1+B*j)])

        # Independent subset-sum coordinates can be prescribed arbitrarily
        # in their rows: a matrix invertible mod 2 acts bijectively mod H.
        # If the other four coordinates are full, this forces a cube.
        bases = [J for J in combinations(range(1,8),3) if J[0]^J[1]^J[2]]
        rowcuts = set()
        for a,b,c in combinations_with_replacement(range(B),3):
            v = support(a,b,c,B)
            for J in bases:
                F = {v[i-1] for i in range(1,8) if i not in J}
                P = {v[i-1] for i in J} - F
                rowcuts.add(tuple(sorted({-full[r] for r in F} |
                                         {-present[r] for r in P})))
        for clause in sorted(rowcuts,key=lambda t:(len(t),t)):
            s.add_clause(clause)

        # For z=M the link is the complete lift of the doubly occupied
        # residues. Encode its exact Schur test, including diagonal pairs.
        doubles = [pool.id() for _ in range(M)]
        for a,d in enumerate(doubles):
            s.add_clause([-(a+1),-(a+M+1),d])
        for a,b in combinations_with_replacement(range(M),2):
            s.add_clause(list({-(M+1),-doubles[a],-doubles[b],-doubles[(a+b)%M]}))

        def forbid(edge):
            s.add_clause([-(x+1) for x in set(edge)])
        # All equal-generator progressions, plus x,x,y obstructions
        # spanning a small number of points or using a dyadic generator.
        for x in range(1,N):
            forbid([x,2*x%N,3*x%N])
            for y in range(1,N):
                if x%(N//16)==0 or y in (3*x%N,(-3*x)%N,5*x%N):
                    forbid(support(x,x,y,N))

        models = cuts = 0
        while monotonic()-start < seconds:
            s.conf_budget(1200)
            sat = s.solve_limited()
            if sat is None:
                continue
            if not sat:
                print("UNSAT",key,"N",N,"target",target,"models",models,
                      "link cuts",cuts,flush=True)
                return False
            models += 1
            model = set(s.get_model())
            A = sum(1 << x for x in range(N) if x+1 in model)
            bad = []
            edges = set()
            for z in bits(A):
                D = A & back(A,z)
                xs = list(bits(D))
                rng.shuffle(xs)
                hit = False
                nlocal = 0
                for x in xs:
                    Ys = D & back(D,x)
                    if not Ys:
                        continue
                    hit = True
                    yy = list(bits(Ys))
                    for y in rng.sample(yy,min(2,len(yy))):
                        edges.add(tuple(sorted(set(support(x,y,z,N)))))
                    nlocal += 1
                    if nlocal == 4:
                        break
                if hit:
                    bad.append(z)
            if not bad:
                rows = []
                for r in range(B):
                    occ = [bool(A & (1 << (r+B*j))) for j in range(H)]
                    if all(occ):
                        rows.append([(0,H-1)])
                        continue
                    intervals = []
                    for j in range(H):
                        if occ[j] and not occ[j-1]:
                            k = j
                            while occ[(k+1)%H]:
                                k = (k+1)%H
                            intervals.append((j,k))
                    rows.append(intervals)
                print("COUNTEREXAMPLE",key,"N",N,"size",A.bit_count(),
                      "inclusive cyclic row endpoints",rows,"bad shifts",bad,flush=True)
                return True
            for edge in sorted(edges,key=lambda e:(len(e),e)):
                forbid(edge)
            cuts += len(edges)
        print("INCOMPLETE",key,"N",N,"models",models,"link cuts",cuts,flush=True)
        return False

for cfg in [(8,32,1,5,False,28),(8,32,2,5,True,36),
            (16,16,2,5,False,45),(8,64,1,5,False,40),
            (16,32,1,5,True,48),(16,32,2,5,False,62)]:
    if search(*cfg):
        break
```
