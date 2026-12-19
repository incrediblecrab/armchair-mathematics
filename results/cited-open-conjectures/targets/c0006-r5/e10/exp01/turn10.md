```python
from itertools import combinations, permutations, combinations_with_replacement
from hashlib import sha256
from threading import Timer
from time import monotonic
from pysat.solvers import Solver

# Replay the eight five-path exclusions without any gap tables or prior
# anchored SAT results. Use the independent inward-walk AP encoding from
# turn 9 and check every proof by RUP with a different solver.
patterns = [
    (1,1,3,7,8), (1,1,4,5,10), (1,1,5,5,9), (1,5,5,5,8),
    (1,4,6,6,7), (1,6,6,6,6), (5,5,6,6,6), (4,5,5,6,7)
]
def build(p):
    n = sum(p)
    V = range(n)
    chains = [range(sum(p[:k]), sum(p[:k+1])) for k in range(5)]
    cr = {i:(k,r) for k,ch in enumerate(chains) for r,i in enumerate(ch,1)}
    clauses = []
    add = clauses.append
    top = 0
    def var():
        nonlocal top
        top += 1
        return top
    def one(xs):
        xs = list(xs)
        add(xs)
        for x,y in combinations(xs,2):
            add([-x,-y])

    O,E,D,B,P,T,S2,S3,S4 = ({} for _ in range(9))
    for i,j in combinations(V,2):
        o = var()
        O[i,j],O[j,i] = o,-o
        e = E[i,j] = E[j,i] = var()
        if cr[i][0] == cr[j][0]:
            add([o])
        for a,b in ((i,j),(j,i)):
            for tab,col in ((D,e),(B,-e)):
                v = tab[a,b] = var()
                add([-v,O[a,b]]); add([-v,col]); add([v,-O[a,b],-col])
            for tab in (P,T,S2,S3,S4):
                tab[a,b] = var()
    for i,j,k in combinations(V,3):
        add([-O[i,j],-O[j,k],O[i,k]])
        add([O[i,j],O[j,k],-O[i,k]])
    for k,ch in enumerate(chains):
        for i,j in zip(ch,ch[1:]): add([E[i,j]])
        for i,j in zip(ch,ch[5:]): add([-E[i,j]])
        if k and p[k] == p[k-1]:
            add([O[chains[k-1][0],ch[0]]])

    # The odd buckets are the ordered Q vertices. Each even bucket is
    # a gap; Q+x forces its role to be L (first three) or R (last three).
    slot = [[var() for _ in range(11)] for i in V]
    ge = [[0]+[var() for _ in range(10)] for i in V]
    L,R,Q = ([var() for i in V] for _ in range(3))
    for i in V:
        one(slot[i]); one((L[i],R[i],Q[i]))
        for t,x in enumerate(slot[i]):
            add([-x,Q[i] if t%2 else L[i] if t<5 else R[i]])
            if t: add([-x,ge[i][t]])
            if t<10: add([-x,-ge[i][t+1]])
        for t in range(2,11):
            add([-ge[i][t],ge[i][t-1]])
    for t in range(1,11,2): one(slot[i][t] for i in V)
    for ch in chains:
        one(Q[i] for i in ch)
        for r,i in enumerate(ch):
            for j in ch[:r]: add([-Q[i],L[j]])
            for j in ch[r+1:]: add([-Q[i],R[j]])
    for i,j in permutations(V,2):
        add([-D[i,j],L[i],R[j]])
        for t in range(1,11):
            add([-O[i,j],-ge[i][t],ge[j][t]])

    # Derive the incident Q indices directly from the paper's AP walk.
    walk = (0,5,1,4,2,3)
    arms = []
    for gap in range(6):
        rank_to_q = [i if i<gap else i-1 for i in range(6)]
        arms.append([rank_to_q[b if a==gap else a]
                     for a,b in zip(walk,walk[1:]) if gap in (a,b)])
    for i in V:
        adj = [var() for _ in range(5)]
        for t,b in enumerate(adj):
            for j in V:
                if i!=j:
                    q = slot[j][2*t+1]
                    add([-q,-b,E[i,j]]); add([-q,b,-E[i,j]])
        for gap,neighbors in enumerate(arms):
            add([-slot[i][2*gap]]+[adj[k] for k in neighbors])

    # P and T are increasing red paths with two and three edges.
    # S2,S3,S4 witness a-f-b, a-f-b-e, a-f-b-e-c, respectively.
    for i,j,k in permutations(V,3):
        add([-D[i,j],-D[j,k],P[i,k]])
        add([-P[i,j],-D[j,k],T[i,k]])
        add([-P[i,j],-T[j,k],-E[i,k]])
        add([-O[i,j],-B[i,k],-B[j,k],S2[j,k]])
        add([-O[j,k],-S2[i,k],-B[i,j],S3[i,j]])
        add([-O[i,j],-S3[i,k],-B[j,k],S4[j,k]])
        add([-O[j,k],-S4[i,k],-B[i,j]])

    for omit,h in [(None,10)]+[(k,15-m) for k,m in enumerate(p) if m>=6]:
        sub = [i for i in V if cr[i][0]!=omit]
        ht = {(i,t):var() for i in sub for t in range(2,h+1)}
        for i in sub:
            k,r = cr[i]
            assert p[k]<=h
            for t in range(2,h+1):
                if t<=r: add([ht[i,t]])
                if t>h-p[k]+r: add([-ht[i,t]])
                if t>2: add([-ht[i,t],ht[i,t-1]])
        for i,j in permutations(sub,2):
            d = D[i,j]
            add([-d,ht[j,2]]); add([-d,-ht[i,h]])
            for t in range(2,h):
                add([-d,-ht[i,t],ht[j,t+1]])
    return top,clauses

def rup(cnf,proof,deadline):
    with Solver(name="m22") as chk:
        for c in cnf:
            if not chk.add_clause(c,no_return=False):
                return True,0
        steps = 0
        for line in (*proof,"0"):
            if line.startswith("d"): continue
            if steps%256==0 and monotonic()>deadline:
                return None,steps
            ints = list(map(int,line.split()))
            assert ints[-1]==0
            c = ints[:-1]
            ok,_ = chk.propagate(assumptions=[-x for x in c])
            assert not ok, ("non-RUP clause",steps,c)
            steps += 1
            if not c or not chk.add_clause(c,no_return=False):
                return True,steps
    raise AssertionError("proof did not reach contradiction")

start = monotonic()
checked = []
for p in patterns:
    if monotonic()>start+260: break
    nv,cnf = build(p)
    with Solver(name="g4",bootstrap_with=cnf,with_proof=True) as s:
        timer = Timer(min(50,max(.1,start+262-monotonic())),s.interrupt)
        timer.daemon = True
        timer.start()
        try:
            ans = s.solve_limited(expect_interrupt=True)
        finally:
            timer.cancel(); timer.join(); s.clear_interrupt()
        if ans is not False:
            print(p,"SAT result",ans,flush=True)
            continue
        proof = s.get_proof() or []
        verified,steps = rup(cnf,proof,min(start+270,monotonic()+35))
        if verified: checked.append(p)
        print(p,"vars/clauses",nv,len(cnf),"UNSAT; RUP verified",verified,
              "checked additions",steps,"proof SHA256",
              sha256("\n".join(proof).encode()).hexdigest(),flush=True)

profiles = [p for p in combinations_with_replacement(range(1,11),5)
            if sum(p)==28 and p[-1]+p[-2]<=15]
def dominates(p,q):
    return all(a>=b for a,b in zip(p,q))
miss = [p for p in profiles if not any(dominates(p,q) for q in checked)]
four = [p for p in combinations_with_replacement(range(1,11),4)
        if sum(p)==28 and p[-1]+p[-2]<=15]
print("four-path profiles requiring the checked triple exclusions:",four,flush=True)
print("five-path profiles covered by independently checked proofs:",
      len(profiles)-len(miss),"of",len(profiles),"uncovered:",miss,flush=True)
```
