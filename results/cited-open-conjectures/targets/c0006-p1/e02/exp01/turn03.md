```python
from itertools import combinations
from threading import Timer
from time import monotonic
import hashlib
import numpy as np
from pysat.card import CardEnc, EncType
from pysat.formula import IDPool
from pysat.solvers import Glucose4, Minisat22

start = monotonic()
n = 34
pairs = list(combinations(range(n), 2))
pool = IDPool()
edge = {ij: pool.id() for ij in pairs}
def r(i,j):
    return edge[min(i,j), max(i,j)]

red_add = {(3,5),(3,6),(30,33)}
blue_add = {(1,33),(2,6),(3,33)}
def seed(i,j):
    return (i,j) in red_add or (j-i >= 4 and (i,j) not in blue_add)
def fixed(p):
    def old(i): return i+1-int(i>p)
    return [v if seed(old(i),old(j)) else -v
            for (i,j),v in edge.items() if p not in (i,j)]
def verify(A):
    W = np.linalg.matrix_power(A,8)
    return (int(W.sum()),int((A*W).sum()),
            sum(not (A[a,e] or A[b,e] or A[b,d] or A[c,d])
                for a,b,c,d,e in combinations(range(len(A)),5)))
def publish(model):
    pos = set(x for x in model if x>0)
    A = np.zeros((n,n),dtype=np.int64)
    for ij,v in edge.items():
        A[ij] = v in pos
    counts = verify(A)
    print("34-vertex model: MP9, MC9, AP5",counts,flush=True)
    assert counts[1:] == (0,0)
    print("Full symmetric red rows, bit j = zero-based column j:",
          " ".join(f"{sum(int(x)<<j for j,x in enumerate(row)):09x}"
                   for row in A+A.T),flush=True)

A = np.zeros((33,33),dtype=np.int64)
for i,j in combinations(range(33),2):
    A[i,j] = seed(i+1,j+1)
print("Lower witness: MP9, MC9, AP5",verify(A),flush=True)
assert verify(A) == (16,0,0)

base = []
for i in range(n):
    ns = [-r(i,j) for j in range(n) if i!=j]
    base.extend(CardEnc.atleast(ns,bound=5,vpool=pool,
                                encoding=EncType.seqcounter).clauses)
S,T,H = {},{},{}
for j in range(1,n):
    for b in range(1,j):
        z = S[b,j] = pool.id()
        base.append([r(b-1,j),z])
        if b>1:
            base.append([-S[b-1,j],z])
    for b in range(j-2,0,-1):
        z = T[b,j] = pool.id()
        base.append([r(b+1,j),z])
        if b+1<j-1:
            base.append([-T[b+1,j],z])
for b in range(1,n):
    for e in range(b+3,n):
        z = H[b,e] = pool.id()
        d = e-1
        base.append([r(b,d),-T[b,d],z])
        if (b,e-1) in H:
            base.append([-H[b,e-1],z])
        base.append([-z,-S[b,e],r(b,e)])

P = {(i,d): r(i,(i+d)%n) for i in range(n) for d in range(1,n)}
for k in (2,4,8):
    Q = {}
    h = k//2
    for i in range(n):
        for d in range(k,n-(9-k)+1):
            z = -r(i,(i+d)%n) if k==8 else pool.id()
            Q[i,d] = z
            for t in range(h,d-h+1):
                base.append([-P[i,t],-P[(i+t)%n,d-t],z])
    P = Q
top = pool.top
assert (top,len(base)) == (8578,47890)

def branch(p):
    loc = IDPool(start_from=top+1)
    V = [(p+i)%n for i in range(1,n)]
    extra = CardEnc.atmost([-r(p,i) for i in V],bound=5,vpool=loc,
                           encoding=EncType.seqcounter).clauses
    level = {(i,k):loc.id() for i in V for k in range(7)}
    ge = {(i,k):loc.id() for i in V for k in range(1,7)}
    for i in V:
        ls = [level[i,k] for k in range(7)]
        extra.append([-r(p,i)]+ls)
        for x in ls:
            extra.append([-x,r(p,i)])
        for a,b in combinations(ls,2):
            extra.append([-a,-b])
        for k in range(1,7):
            extra.append([-level[i,k],ge[i,k]])
            if k>1:
                extra.append([-ge[i,k],ge[i,k-1]])
    for k in range(7):
        extra.extend(CardEnc.equals([level[i,k] for i in V],bound=4,
                                   vpool=loc,encoding=EncType.seqcounter).clauses)
    for i,j in combinations(V,2):
        for k in range(7):
            h = r(p,i) if k==0 else ge[i,k]
            extra.append([-h,-r(i,j),-level[j,k]])
    return base+extra

def check_rup(formula,proof):
    # Independent engine, unit propagation only. Keeping deleted clauses
    # is sound: every retained lemma has already been proved from the input.
    with Minisat22(bootstrap_with=formula) as checker:
        if not checker.propagate()[0]:
            return (True,0)
        checked = 0
        for line in proof:
            if line.startswith("d "):
                continue
            fields = list(map(int,line.split()))
            assert fields and fields[-1]==0 and 0 not in fields[:-1]
            clause = fields[:-1]
            ok,_ = checker.propagate(assumptions=[-x for x in clause])
            if ok:
                return (False,("non-RUP addition",checked,clause[:15]))
            checked += 1
            if not clause:
                return (True,checked)
            if not checker.add_clause(clause,no_return=False):
                return (True,checked)
        return (False,("no checked contradiction",checked))

# AP5-free: in each column j of blue predecessors, charge its first and
# last entries to j (at most 2n-3 total). Each interior entry b can occur
# in only one column: two columns d<e yield a<b<c<d<e and ae,be,bd,cd
# blue. There are at most n-3 distinct interior labels. Hence e_blue<=96.
# Min blue degree >=5 therefore forces at least 6*34-2*96 = 12 degree-5
# vertices. Eliminating ANY 23 pivot ranks exhausts all colourings.
needed = n - (6*n - 2*(3*n-6)) + 1
assert needed == 23
checked_pivots = []
order = [n-1,1,n-2] + list(range(2,n-2)) + [0]
for p in order:
    if monotonic()-start>260:
        break
    F = branch(p)
    with Glucose4(bootstrap_with=F,with_proof=True) as prover:
        prover.set_phases(fixed(p))  # preferences only; NO seed assumptions
        timer = Timer(5.5,prover.interrupt)
        timer.start()
        try:
            ans = prover.solve_limited(expect_interrupt=True)
        finally:
            timer.cancel()
            timer.join()
            prover.clear_interrupt()
        if ans is True:
            publish(prover.get_model())
            break
        if ans is None:
            print("pivot",p+1,"UNKNOWN",flush=True)
            continue
        proof = prover.get_proof()
    valid,detail = check_rup(F,proof)
    if not valid:
        print("pivot",p+1,"UNVERIFIED",detail,"proof lines",len(proof),flush=True)
        continue
    checked_pivots.append(p+1)
    digest = hashlib.sha256("\n".join(proof).encode("ascii")).hexdigest()
    print("pivot",p+1,"RUP checked additions",detail,
          "proof SHA256",digest,flush=True)
    if len(checked_pivots)>=needed:
        break
print("Proof-checked excluded pivot ranks:",checked_pivots,flush=True)
print("Maximum remaining pivot ranks:",n-len(checked_pivots),
      "; required distinct degree-5 vertices:",12,flush=True)
if len(checked_pivots)>=needed:
    print("Unrestricted N=34 UNSAT by checked covering; R_ord(MC9,AP5)=34.")
```
