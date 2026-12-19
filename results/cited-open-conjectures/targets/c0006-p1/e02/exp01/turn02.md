```python
from itertools import combinations
from time import monotonic
from threading import Timer
import shutil
import numpy as np
from pysat.solvers import Minisat22, Glucose4
from pysat.card import CardEnc, EncType, ITotalizer
from pysat.formula import IDPool

start = monotonic()
n = 34
pairs = list(combinations(range(n), 2))
pool = IDPool()
edge = {ij: pool.id() for ij in pairs}
def r(i,j):
    return edge[min(i,j), max(i,j)]

def limited(s, seconds, assumptions=()):
    if seconds <= 0:
        return None
    t = Timer(seconds, s.interrupt)
    t.start()
    try:
        return s.solve_limited(assumptions=list(assumptions), expect_interrupt=True)
    finally:
        t.cancel()
        t.join()
        s.clear_interrupt()

# A vertex with >=29 red neighbours gives a red MC9: in cyclic order
# following it, these neighbours contain a red MP8. Otherwise their
# longest-red-path levels give 7 blue cliques, each of size at most 4.
blue = []
for i in range(n):
    ns = [-r(i,j) for j in range(n) if i != j]
    blue.extend(CardEnc.atleast(ns, bound=5, vpool=pool,
                                encoding=EncType.seqcounter).clauses)

# S[b,j], T[b,j] flag a blue predecessor of j strictly before b,
# respectively strictly between b and j. Only forcing implications are needed.
S,T,H = {},{},{}
for j in range(1,n):
    for b in range(1,j):
        z = S[b,j] = pool.id()
        blue.append([r(b-1,j), z])
        if b > 1:
            blue.append([-S[b-1,j], z])
    for b in range(j-2,0,-1):
        z = T[b,j] = pool.id()
        blue.append([r(b+1,j), z])
        if b+1 < j-1:
            blue.append([-T[b+1,j], z])
for b in range(1,n):
    for e in range(b+3,n):
        # H[b,e]: there already exist b<c<d<e with bd,cd blue.
        z = H[b,e] = pool.id()
        d = e-1
        blue.append([r(b,d), -T[b,d], z])
        if (b,e-1) in H:
            blue.append([-H[b,e-1], z])
        blue.append([-z, -S[b,e], r(b,e)])

base = blue.copy()
# Red MC9 is invariant under cyclic shifts. Use all clockwise arcs for
# paths of 2,4,8 edges; a red 8-edge path forces its closing edge blue.
P = {(i,d): r(i,(i+d)%n) for i in range(n) for d in range(1,n)}
for k in (2,4,8):
    Q = {}
    h = k//2
    for i in range(n):
        for d in range(k,n-(9-k)+1):
            z = -r(i,(i+d)%n) if k == 8 else pool.id()
            Q[i,d] = z
            for t in range(h,d-h+1):
                base.append([-P[i,t], -P[(i+t)%n,d-t], z])
    P = Q
top = pool.top
print("Strengthened CNF variables/clauses:", top, len(base), flush=True)

red_add = {(3,5),(3,6),(30,33)}
blue_add = {(1,33),(2,6),(3,33)}
def seed(i,j):
    return (i,j) in red_add or (j-i >= 4 and (i,j) not in blue_add)
def fixed(p):
    def old(i): return i+1-int(i>p)
    return [v if seed(old(i),old(j)) else -v
            for (i,j),v in edge.items() if p not in (i,j)]

def publish(model,p):
    pos = {x for x in model if x>0}
    A = np.zeros((n,n),dtype=np.int64)
    for ij,v in edge.items():
        A[ij] = v in pos
    W = np.linalg.matrix_power(A,8)
    counts = int(W.sum()), int((A*W).sum()), sum(
        not any((A[a,e],A[b,e],A[b,d],A[c,d]))
        for a,b,c,d,e in combinations(range(n),5))
    print("red MP9, red MC9, blue AP5:", counts, flush=True)
    assert counts[1:] == (0,0)
    if p is not None:
        print("inserted rank",p+1,"old-edge changes",
              sum((v>0) != (abs(v) in pos) for v in fixed(p)))
    print("Full symmetric red rows, hex, bit j = zero-based column j:",
          " ".join(f"{sum(int(x)<<j for j,x in enumerate(row)):09x}"
                   for row in A+A.T),flush=True)

def main():
    with Minisat22(bootstrap_with=blue) as s:
        val = limited(s,5)
        print("AP5 avoidance plus minimum blue degree 5:", val,flush=True)
        if val is False:
            print("This relaxation alone was UNSAT; independent proof check needed.",
                  flush=True)
            return

    # Start from the certified radius 4. Search the next radii at every
    # position, retaining all learnt clauses for that position.
    bounds = [4]*n
    status = {}
    for p in range(n):
        ass = fixed(p)
        with ITotalizer(lits=[-x for x in ass], ubound=16, top_id=top) as card:
            with Minisat22(bootstrap_with=base) as s:
                s.append_formula(card.cnf.clauses)
                s.set_phases(ass)
                for k,sec in ((8,1.3),(12,1.2),(16,1.0)):
                    ans = limited(s,sec,[-card.rhs[k]])
                    status[p+1,k] = ans
                    if ans is True:
                        publish(s.get_model(),p)
                        return
                    if ans is False:
                        bounds[p] = k
                    else:
                        # Recover a tighter certified intermediate radius.
                        mid = (bounds[p]+k)//2
                        if mid>bounds[p]:
                            ans = limited(s,0.65,[-card.rhs[mid]])
                            if ans is True:
                                publish(s.get_model(),p)
                                return
                            if ans is False:
                                bounds[p] = mid
                        break
    print("Certified excluded edit radii by insertion rank:",bounds,flush=True)

    # Every AP5-free blue graph has <=3n-6 edges. In each column of
    # predecessors remove the first and last; each interior edge uses a
    # distinct left endpoint (two would give an AP5). Thus some degree
    # is <=5. In an avoiding colouring that vertex must have degree 5.
    # Split unrestricted SAT on which vertex is such a pivot. Its 28 red
    # neighbours occupy seven longest-path levels, four per level.
    proved = []
    order = [0,n-1,1,n-2] + list(range(2,n-2))
    for ix,p in enumerate(order):
        rem = 267-(monotonic()-start)
        if rem < 1:
            break
        budget = min(9,rem/(n-ix))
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
        with Glucose4(bootstrap_with=base) as s:
            s.append_formula(extra)
            s.set_phases(fixed(p))
            ans = limited(s,budget)
            if ans is True:
                publish(s.get_model(),None)
                return
            if ans is False:
                proved.append(p+1)
    print("Degree-5 pivot ranks UNSAT (other edges unrestricted):",proved,
          "; unproved ranks:",[i for i in range(1,n+1) if i not in proved],flush=True)
    print("Proof-checker executables:",
          {k:shutil.which(k) for k in ("drat-trim","gratgen","lrat-check")},flush=True)

main()
```
