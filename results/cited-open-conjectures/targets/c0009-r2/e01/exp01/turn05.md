```python
from itertools import combinations
from hashlib import sha256
from multiprocessing import get_context
from pysat.card import CardEnc
from pysat.formula import IDPool
from pysat.solvers import Solver

# Pack the directly checked lower witness in lexicographic edge order,
# with edge (0,1) in the least significant bit.
upper_neighbors = [
    (12,14,16,17,18),(9,13,15,16,17,18),(6,8,9,13,15,16,18),
    (4,5,6,8,9,13,15,16),(7,10,11,12,14,17,18),(7,10,11,12,14,17,18),
    (7,10,11,12,14,17),(8,9,13,15,16),(10,11,12,14,17),(10,11,12,14),
    (13,15,16),(13,15,16),(13,15),(14,),(15,),(),(),(),()
]
E19 = list(combinations(range(19),2))
mask = sum(1 << k for k,(i,j) in enumerate(E19) if j in upper_neighbors[i])
blue = {e for k,e in enumerate(E19) if (mask >> k) & 1}
path = (0,8,1,7,2,6,3,5,4)
counts = [sum(all(tuple(sorted((s[i],s[j]))) not in blue for i,j in zip(p,p[1:]))
              for s in combinations(range(19),9))
          for p in (path, tuple(8-i for i in path))]
tri = sum(all(e in blue for e in combinations(t,2)) for t in combinations(range(19),3))
assert (len(blue), counts, tri) == (70, [0,0], 0)
print("19-vertex hex witness:", hex(mask), "forward/reflected:", counts,
      "blue triangles:", tri, flush=True)

def upper(m):
    n = 20
    V = range(n)
    pairs = list(combinations(V,2))
    pool = IDPool()
    B = {e: pool.id() for e in pairs}
    F = [[-B[i,j],-B[i,k],-B[j,k]] for i,j,k in combinations(V,3)]
    def edge(i,j):
        return B[min(i,j),max(i,j)]
    def either(a,b):
        t = pool.id()
        F.extend(([-a,t],[-b,t],[a,b,-t]))
        return t
    def both(a,b):
        return -either(-a,-b)
    def equals(xs,k):
        F.extend(CardEnc.equals(xs,k,vpool=pool).clauses)

    deficit = []
    for v in V:
        d = [pool.id() for _ in range(4)]
        deficit.append(d)
        F.extend([-d[i+1],d[i]] for i in range(3))
        equals([edge(v,u) for u in V if u != v]+d, 8)
    equals(sum(deficit,[]),160-2*m)

    # A red K8 on the neighbors of v extends to a forbidden path if an
    # exterior vertex has a red edge to the opposite end of the K8.
    for v in V:
        ns = [u for u in V if u != v]
        first, last = {}, {}
        for order, ext in ((ns,first),(ns[::-1],last)):
            seen = None
            for u in order:
                x = edge(v,u)
                ext[u] = x if seen is None else both(x,-seen)
                seen = x if seen is None else either(seen,x)
        for i,j in combinations(ns,2):
            guard = [deficit[v][0],-first[i],-last[j]]
            F.extend(guard+[edge(y,j)] for y in range(i))
            F.extend(guard+[edge(i,y)] for y in range(j+1,n))

    for start in (True,False):
        cur = {p:-x for p,x in B.items()}
        lo, hi = 0,n-1
        waste = []
        for step in range(7):
            col = start != bool(step%2)
            scans = ([[(i,j) for i in range(lo,j)] for j in range(lo+1,hi+1)]
                     if col else
                     [[(i,j) for j in range(hi,i,-1)] for i in range(lo,hi)])
            nxt = {}
            for scan in scans:
                seen = cur[scan[0]]
                for p in scan[1:]:
                    old = cur[p]
                    if step == 6:
                        F.append([-seen,B[p]])
                    else:
                        # The new edge need only be red, not previously reachable.
                        new = both(seen,-B[p])
                        nxt[p] = new
                        if step:
                            gain = pool.id()
                            F.append([-new,old,gain])
                            waste.append(gain)
                    seen = either(seen,old)
                waste.append(-seen)
            cur = nxt
            lo += int(col)
            hi -= int(not col)
        # Each nonempty scan loses exactly its first old edge and retains
        # all later old edges. Other red edges can become newly reachable.
        # Thus |final| = (190-m) - 112 + empty_scans + gains = 0.
        F.extend(CardEnc.atmost(waste,m-78,vpool=pool).clauses)

    with Solver(name="g4",bootstrap_with=F,with_proof=True) as s:
        sat = s.solve()
        print("Exact unrestricted m =", m, "SAT =", sat, "variables",pool.top,
              "clauses",len(F),flush=True)
        assert not sat
        proof = s.get_proof()

    # Replay every addition using only unit propagation, not a second SAT
    # search. Retaining deleted, previously proved clauses is sound for RUP.
    # Guard unit clauses so a root conflict is visible to propagate().
    z = pool.top + 1
    def guarded(c):
        return c if len(c)>1 else [-z]+c
    checked = 0
    digest = sha256()
    with Solver(name="m22",bootstrap_with=map(guarded,F)) as checker:
        for line in proof + ["0"]:
            if line.startswith("d"):
                continue
            lits = list(map(int,line.split()))
            assert lits[-1] == 0
            c = lits[:-1]
            consistent,_ = checker.propagate(assumptions=[z]+[-x for x in c])
            if consistent:
                print("RUP replay failed at addition", checked+1, "m =",m,flush=True)
                return
            checked += 1
            digest.update((" ".join(map(str,c+[0]))+"\n").encode())
            if not c:
                print("CHECKED empty clause; m =",m,"RUP additions =",checked,
                      "addition-stream SHA256 =",digest.hexdigest(),flush=True)
                return
            checker.add_clause(guarded(c))

for m in (78,79,80):
    job = get_context("fork").Process(target=upper,args=(m,))
    job.start()
    job.join(90)
    if job.is_alive():
        job.terminate()
        job.join()
        print("Time limit on proof generation/replay for m =",m,flush=True)
    elif job.exitcode != 0:
        print("Upper run failed for m =",m,"exit code",job.exitcode,flush=True)
```
