```python
from pathlib import Path
import tempfile

work = Path(tempfile.mkdtemp(prefix="mc6-ap6-27-", dir=".")).resolve()
source = r'''
import hashlib, random, threading, time
from itertools import combinations
import numpy as np
from pysat.card import CardEnc, EncType
from pysat.formula import CNF, IDPool
from pysat.solvers import Glucose4, Minisat22

n = 27
V = range(n)
pairs = list(combinations(V, 2))
upper = np.triu(np.ones((n,n), dtype=np.int64), 1)
rng = random.Random(6627)

def mask(A):
    return sum(int(A[i,j]) << t for t,(i,j) in enumerate(pairs))

def direct(A):
    red = blue = total = 0
    for a,b,c,d,e,f in combinations(V,6):
        total += 1
        red += int(all((A[a,b],A[b,c],A[c,d],A[d,e],A[e,f],A[a,f])))
        blue += int(not any((A[a,f],A[b,f],A[b,e],A[c,e],A[c,d])))
    print("DIRECT", hex(mask(A)), "red_MC6", red, "blue_AP6", blue,
          "tuples_each", total, flush=True)
    return red,blue

def layers(A):
    red = [None,A]
    for _ in range(4):
        red.append(red[-1] @ A)
    B = upper-A
    blue = [None,B]
    for d in range(2,6):
        Z = blue[-1]
        sums = Z.cumsum(1) if d%2 == 0 else Z[::-1].cumsum(0)[::-1]
        blue.append(B*(sums-Z))
    return red,blue

def score(A):
    R,B = layers(A)
    return int((R[5]*A).sum()+B[5].sum())

def bad_edges(A):
    R,B = layers(A)
    rc = R[5]*A
    red = rng.randrange(int(rc.sum()+B[5].sum())) < rc.sum()
    i,j = map(int,rng.choice(np.argwhere(rc if red else B[5])))
    edges = [(i,j)]
    for d in range(5,1,-1):
        if red:
            h = rng.choice([h for h in range(i+1,j) if A[i,h] and R[d-1][h,j]])
            edges.append((i,h))
            i = h
        elif d%2:
            i = rng.choice([h for h in range(i+1,j) if B[d-1][h,j]])
            edges.append((i,j))
        else:
            j = rng.choice([h for h in range(i+1,j) if B[d-1][i,h]])
            edges.append((i,j))
    if red:
        edges.append((i,j))
    return edges

# The old mask affects initial phases only. No edge assignment is an assumption.
oldmask = int("154e3c507c7f0fc1fe1ff8ff83ff87ff82fffd7ffefffa0bfff1fff40",16)
old = np.zeros((22,22),dtype=np.int64)
for t,(i,j) in enumerate(combinations(range(22),2)):
    old[i,j] = (oldmask>>t)&1
seeds = {}
def seed(A):
    m = mask(A)
    if m not in seeds:
        seeds[m] = (score(A),A.copy())
seed(np.triu(np.ones_like(upper),5))
for cut in range(23):
    for threshold in (0,2,4,6):
        for mode in range(3):
            A = upper.copy()
            for i,j in pairs:
                u = i if i<cut else i-5 if i>=cut+5 else None
                v = j if j<cut else j-5 if j>=cut+5 else None
                if u is not None and v is not None:
                    A[i,j] = 1 if i<cut<=j-5 and v-u<=threshold else old[u,v]
                elif mode==1 and j<22:
                    A[i,j] = old[i,j]
                elif mode==2 and i>=5:
                    A[i,j] = old[i-5,j-5]
                else:
                    A[i,j] = j-i>=5
            seed(A)
ranked = sorted(seeds.values(),key=lambda z:z[0])
best, hint = ranked[0][0],ranked[0][1].copy()
print("phase seeds",len(ranked),"best initial violations",best,flush=True)
start = time.monotonic()
steps = 0
while best and time.monotonic()-start < 15:
    A = hint.copy() if rng.random()<0.65 else rng.choice(ranked[:24])[1].copy()
    tabu = {}
    for step in range(100):
        moves = []
        for ij in bad_edges(A):
            A[ij] ^= 1
            s = score(A)
            A[ij] ^= 1
            moves.append((s,ij))
        allowed = [(s,ij) for s,ij in moves if tabu.get(ij,-1)<=step or s<best]
        allowed = allowed or moves
        rng.shuffle(allowed)
        s,ij = rng.choice(allowed) if rng.random()<0.12 else min(allowed,key=lambda x:x[0])
        A[ij] ^= 1
        tabu[ij] = step+rng.randrange(3,10)
        steps += 1
        if s<best:
            best,hint = s,A.copy()
        if not best or time.monotonic()-start>=15:
            break
print("phase search",steps,"moves; best violations",best,flush=True)
direct(hint)
(work/"phase.hex").write_text(hex(mask(hint))+"\n")

pents = [p for p in combinations(V,5)
         if all(hint[p[i-1],p[i]] if i else hint[p[0],p[-1]] for i in range(5))]
pm = {p:sum(1<<i for i in p) for p in pents}

def run(case, seconds):
    pool = IDPool()
    C = CNF()
    phases = []
    def var(value):
        z = pool.id()
        phases.append(z if value else -z)
        return z
    def add(*cl):
        C.append(list(cl))
    def mark(S):
        M = [var(i in S) for i in V]
        C.extend(CardEnc.equals(M,bound=5,vpool=pool,encoding=EncType.seqcounter).clauses)
        return M

    E = {(i,j):var(hint[i,j]) for i,j in pairs}
    def edge(i,j):
        return E[min(i,j),max(i,j)]

    def forbid_cycle(k,X,H):
        prev = X
        Z = H
        for d in range(2,k-1):
            Z = Z @ H
            cur = {}
            for i,j in pairs:
                if j-i>=d:
                    cur[i,j] = z = var(Z[i,j]!=0)
                    for h in range(i+d-1,j):
                        add(-prev[i,h],-X[h,j],z)
            prev = cur
        for i,j in pairs:
            for h in range(i+k-2,j):
                add(-prev[i,h],-X[h,j],-X[i,j])

    forbid_cycle(6,E,hint)
    _,B = layers(hint)
    prev = {ij:-v for ij,v in E.items()}
    for d in range(2,6):
        cur = {}
        for i,j in pairs:
            if j-i<d:
                continue
            tail = []
            if d<5:
                cur[i,j] = z = var(B[d][i,j]!=0)
                tail = [z]
            inner = ((h,j) for h in range(i+1,j-d+2)) if d%2 else (
                     (i,h) for h in range(i+d-1,j))
            for ij in inner:
                add(E[i,j],-prev[ij],*tail)
        prev = cur

    # A true frontier means that i is marked and no mark has yet been
    # passed clockwise from i. The next marked vertex closes this gap.
    def perimeter(M,S,insert):
        for i in V:
            frontier = M[i]
            gap = []
            for d in range(1,n-3):
                j = (i+d)%n
                add(-frontier,-M[j],edge(i,j))
                if insert:
                    for h in gap:
                        add(-frontier,-M[j],-edge(i,h),-edge(h,j))
                if d<n-4:
                    gap.append(j)
                    z = var(i in S and not any(h in S for h in gap))
                    add(-frontier,M[j],z)
                    add(-z,frontier)
                    add(-z,-M[j])
                    frontier = z

    P = pents[0] if pents else tuple(range(5))
    Q = next((q for q in pents if set(P).isdisjoint(q)),tuple(range(5,10)))
    if case==2 and pents:
        sample = rng.sample(pents,min(150,len(pents)))
        P = min(sample,key=lambda p:sum((pm[p]&m)==0 for m in pm.values()))
    M = mark(P)
    perimeter(M,P,True)
    if case==1:
        T = mark(Q)
        perimeter(T,Q,True)
        for i in V:
            add(-M[i],-T[i])
    else:
        F = H = None
        H = hint.copy()
        H[list(P),:] = 0
        H[:,list(P)] = 0
        F = {}
        for i,j in pairs:
            F[i,j] = z = var(H[i,j])
            add(-E[i,j],M[i],M[j],z)
            add(-z,E[i,j])
            add(-z,-M[i])
            add(-z,-M[j])
        forbid_cycle(5,F,H)

        # Name the five primary anchors in increasing order.
        rows = [[var(i==P[t]) for i in V] for t in range(5)]
        for t,row in enumerate(rows):
            add(*row)
            for i,j in pairs:
                add(-row[i],-row[j])
            for i in V:
                add(-row[i],M[i])
                if t:
                    add(-row[i],*rows[t-1][:i])
        for t,row in enumerate(rows):
            w = next((q for q in pents if set(q)&set(P)=={P[t]}),
                     tuple(sorted([P[t]]+[i for i in V if i not in P][:4])))
            W = mark(w)
            perimeter(W,w,False)
            for i in V:
                add(-row[i],W[i])
                add(-M[i],-W[i],row[i])

    path = work/f"case{case}.cnf"
    C.to_file(str(path))
    print("CASE",case,"variables",C.nv,"clauses",len(C.clauses),"CNF sha256",
          hashlib.sha256(path.read_bytes()).hexdigest(),flush=True)
    with Glucose4(with_proof=True) as solver:
        solver.append_formula(C)
        solver.set_phases(phases)
        timer = threading.Timer(seconds,solver.interrupt)
        timer.daemon = True
        timer.start()
        try:
            ans = solver.solve_limited(expect_interrupt=True)
        finally:
            timer.cancel()
            timer.join()
        print("CASE",case,"solver",ans,"stats",solver.accum_stats(),flush=True)
        if ans is True:
            model = set(solver.get_model())
            assert all(any(l in model for l in cl) for cl in C.clauses)
            A = np.zeros_like(upper)
            for ij,z in E.items():
                A[ij] = z in model
            assert direct(A)==(0,0)
            print("primary", [i+1 for i in V if M[i] in model],flush=True)
            if case==1:
                print("second", [i+1 for i in V if T[i] in model],flush=True)
            (work/f"case{case}.hex").write_text(hex(mask(A))+"\n")
        elif ans is False:
            proof = solver.get_proof()
            pp = work/f"case{case}.drat"
            pp.write_text("\n".join(proof)+"\n")
            print("proof",pp,"lines",len(proof),"sha256",
                  hashlib.sha256(pp.read_bytes()).hexdigest(),flush=True)
            # Ignoring deletions is sound for RUP additions. Never count an
            # unverified RAT addition or an absent empty clause as a proof.
            with Minisat22(bootstrap_with=CNF(from_file=str(path))) as check:
                additions = 0
                empty = False
                for line in pp.read_text().splitlines():
                    if line.startswith("d "):
                        continue
                    a = list(map(int,line.split()))
                    assert a and a.pop()==0
                    ok,_ = check.propagate(assumptions=[-x for x in a])
                    if ok:
                        print("RUP check incomplete at addition",additions+1,flush=True)
                        break
                    check.add_clause(a)
                    additions += 1
                    if not a:
                        empty = True
                        break
                print("CASE",case,"checked RUP additions",additions,"empty",empty,flush=True)

for case in (1,2):
    run(case,80)
'''
(work/"experiment.py").write_text("from pathlib import Path\nwork=Path(__file__).resolve().parent\n"+source)
print("artifacts",work,flush=True)
exec(compile(source,str(work/"experiment.py"),"exec"))
```
