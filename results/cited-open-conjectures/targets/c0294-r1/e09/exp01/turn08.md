```python
from itertools import combinations
from threading import Timer
from time import monotonic
from hashlib import sha256
from pysat.card import CardEnc, EncType
from pysat.formula import IDPool
from pysat.solvers import Glucose4, Minisat22

# Produce and independently replay proofs for the pair reductions.
# Minisat22 is used only for unit propagation, never for a SAT search.
def replay(cnf, proof):
    digest = sha256()
    checked = 0
    with Minisat22(bootstrap_with=cnf) as db:
        for line in list(proof) + ["0"]:
            terms = line.split()
            if terms[0] == "d":
                continue  # retaining verified consequences only strengthens BCP
            nums = list(map(int, terms))
            assert nums[-1] == 0 and 0 not in nums[:-1]
            c = nums[:-1]
            ok, _ = db.propagate(assumptions=[-x for x in c])
            if ok:
                raise AssertionError(("non-RUP addition", checked, c[:30]))
            checked += 1
            digest.update((" ".join(map(str, nums)) + "\n").encode())
            if not c or not db.add_clause(c, no_return=False):
                return checked, digest.hexdigest()[:16]
    raise AssertionError("no checked contradiction")

def pair(q, p):
    pool = IDPool()
    F = []
    def cap(xs, k):
        if k < len(xs):
            F.extend(CardEnc.atmost(xs, k, vpool=pool,
                                    encoding=EncType.seqcounter).clauses)
    P,N,H = [[[pool.id() for j in range(p)] for i in range(q)] for _ in range(3)]
    for i in range(q):
        for j in range(p):
            x,y,h = P[i][j],N[i][j],H[i][j]
            F.extend(([x,y,h],[-x,-y],[-x,-h],[-y,-h]))
            F.append([-h,H[0][0]])
            F.append([-P[i][(j+1)%p],-N[(i+1)%q][j]])
    for M in (H,list(zip(*H))):
        for row in M:
            cap(list(row),2)
            for j in range(len(row)):
                F.append([-row[j],-row[(j+1)%len(row)]])
    for i,k in combinations(range(q),2):
        for j,l in combinations(range(p),2):
            for triple in combinations((H[i][j],H[i][l],H[k][j],H[k][l]),3):
                F.append([-x for x in triple])
            for s,t in ((j,l),(l,j)):
                # Cuts at i,k and s,t. The rejoined cycle traverses
                # i -> s+1 ... t -> i+1 ... k -> t+1 ... s -> k+1 ... i.
                F.append([-P[i][(s+1)%p],-P[k][(t+1)%p],
                          -N[(i+1)%q][t],-N[(k+1)%q][s]])
    holes = sum(H,[])
    if q+p <= 12:
        for M in (P,N):
            cap(holes+[-x for row in M for x in row],q*p-1)
    else:
        assert q+p == 15
        hmax = min(2*q,10)
        score2 = {3:14,4:16,5:16,6:18,7:16}[q]
        cap(holes,hmax)
        low = (q*p-hmax-score2+1)//2
        for M in (P,N):
            cap([-x for row in M for x in row],q*p-low)
            for row in M:
                cap(row,9)
    return F

begin = monotonic()
done = []
cases = [(q,p) for q in range(3,7) for p in range(q,13-q)]
cases += [(q,15-q) for q in range(3,8)]
for q,p in cases:
    if monotonic()-begin > 245:
        print("remaining:", [x for x in cases if x not in done], flush=True)
        break
    F = pair(q,p)
    with Glucose4(bootstrap_with=F, with_proof=True) as solver:
        timer = Timer(22,solver.interrupt)
        timer.start()
        try:
            ans = solver.solve_limited(expect_interrupt=True)
        finally:
            timer.cancel()
        if ans is not False:
            print((q,p),"SAT or interrupted:",ans,flush=True)
            continue
        proof = solver.get_proof()
    count, digest = replay(F,proof)
    done.append((q,p))
    print((q,p),"checked UNSAT; CNF clauses, RUP steps, prefix hash:",
          len(F),count,digest,flush=True)
print("checked",len(done),"of",len(cases),"elapsed",round(monotonic()-begin,2))
```
