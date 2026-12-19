```python
from itertools import combinations as C
from math import comb
from threading import Timer
from time import monotonic
from collections import Counter
from pysat.solvers import Solver
from pysat.card import CardEnc, EncType

clock = monotonic()
V = tuple(range(1,26))
E = {ij:i for i,ij in enumerate(C(V,2),1)}  # positive = red

def solve(s, seconds):
    t = Timer(seconds, s.interrupt)
    t.daemon = True
    t.start()
    try:
        return s.solve_limited(expect_interrupt=True)
    finally:
        t.cancel()
        t.join()
        s.clear_interrupt()

def rup(F, proof, seconds):
    deadline = monotonic()+seconds
    steps = 0
    with Solver(name='m22', bootstrap_with=F) as checker:
        for line in list(proof)+['0']:
            if line.startswith('d'):
                continue
            if steps % 128 == 0 and monotonic()>deadline:
                return None
            row = list(map(int,line.split()))
            assert row[-1]==0
            clause = row[:-1]
            if checker.propagate(assumptions=[-x for x in clause])[0]:
                return None
            steps += 1
            if not clause:
                return steps
            checker.add_clause(clause)
    return None

# Certify the one small Ramsey lemma needed below.
W = tuple(range(1,12))
small = [[-E[ij] for ij in C(X,2)] for X in C(W,4)]
small += [[E[a,d],E[b,d],E[b,c]] for a,b,c,d in C(W,4)]
with Solver(name='g4', bootstrap_with=small, with_proof=True) as s:
    assert s.solve() is False
    steps = rup(small,s.get_proof(),30)
    assert steps is not None
    print("Checked K4/AP4 upper bound on 11; RUP steps:",steps,flush=True)

# Every AP4-free blue edge bd is either the first blue edge in column d
# or the shortest right-going blue edge in row b: otherwise ad,bd,bc
# are blue for a<b<c<d. These two classes have union size <=2n-2.
# On 15 vertices, avoiding a red K5 forces every red degree <=10 by
# the checked lemma, hence blue degree >=4 and at least 30 blue edges.
assert 15*4//2 > 2*15-2
# Thus the nonstarts in P number <=14; |P|<=18, or p<=19.
print("Excluded p=20,21,22; Q placements:",sum(comb(25-p,3) for p in (20,21,22)),flush=True)

base = [[-E[ij] for ij in C(X,2)] for X in C(V,5)]
base += [[E[a,f],E[b,f],E[b,e],E[c,e],E[c,d]] for a,b,c,d,e,f in C(V,6)]

# Propagation summaries, in addition to all original clauses.
# L[b,q]: q has a blue neighbour <b.
# R[b,q]: b has a blue neighbour strictly between b and q.
# A[b,q]: b starts a blue AP4 with greatest vertex <q.
top = len(E)
def fresh():
    global top
    top += 1
    return top

L,R,A = ({ij:fresh() for ij in E} for _ in range(3))
for b,q in E:
    if b>1:
        base.extend(([E[b-1,q],L[b,q]],[-L[b-1,q],L[b,q]]))
    if q>b+1:
        base.extend(([E[b,q-1],R[b,q]],[-R[b,q-1],R[b,q]],
                     [-A[b,q-1],A[b,q]]))
    base.append([-A[b,q],-L[b,q],E[b,q]])
for b,c,e in C(V,3):
    if e<25 and c+1<e:
        base.append([E[b,e],E[c,e],-R[c,e],A[b,e+1]])
base_top = top

def atmost(F,lits,k):
    global top
    if k>=len(lits):
        return
    cnf = CardEnc.atmost(lits,bound=k,top_id=top,encoding=EncType.seqcounter)
    top = max(top,cnf.nv)
    F.extend(cnf.clauses)

def branch(Q):
    global top
    top=base_top
    p=Q[0]
    P=tuple(range(1,p))
    m=len(P)
    F=base.copy()
    F.extend([E[ij]] for ij in C(Q,2))
    F.extend([-E[ij] for ij in C(X,2)] for X in C(V[p:],4))
    S = {b:A[b,p] for b in P}
    for b in P:
        F.append([-E[b,q] for q in Q])
        for q in Q:
            F.append([-S[b],E[b,q],-L[b,q]])
        if b+3>=p:
            F.append([-S[b]])
    atmost(F,list(S.values()),4)
    atmost(F,[-v for v in S.values()],14)

    # For every T inside Q, its common red neighbours in the prefix
    # cannot contain a red K_(5-|T|). Among the unmarked vertices they
    # are additionally AP4-free. Bounds 3 and 10 are immediate/checked;
    # 7 follows since a triangle-free red graph on 8 avoiding blue AP4
    # has red degrees <=3, hence >=16 blue edges, more than 2*8-2.
    for h in (1,2,3):
        cap=(10,7,3)[h-1]
        for T in C(Q,h):
            common=[]
            for b in P:
                v=fresh()
                F.append([S[b],*[-E[b,q] for q in T],v])
                common.append(v)
            atmost(F,common,cap)
            if h==3:
                common=[]
                for b in P:
                    v=fresh()
                    F.append([*[-E[b,q] for q in T],v])
                    common.append(v)
                atmost(F,common,5)
    return F

def verify(model,Q):
    pos=set(x for x in model if x>0)
    red={ij for ij,i in E.items() if i in pos}
    k5=sum(all(ij in red for ij in C(X,2)) for X in C(V,5))
    ap6=sum(all(ij not in red for ij in ((a,f),(b,f),(b,e),(c,e),(c,d)))
            for a,b,c,d,e,f in C(V,6))
    assert (k5,ap6)==(0,0)
    print("25-vertex witness",Q,"counts",k5,ap6,"mask",
          hex(sum(1<<(E[ij]-1) for ij in red)),flush=True)

# Start with every placement at the largest surviving p. Also sample
# short-prefix/long-suffix branches; do not infer anything from timeouts.
for p in (19,7,18,8,17,9,16,10,15):
    triples=list(C(range(p+1,26),3))
    if p!=19:
        triples=[triples[i] for i in sorted({0,len(triples)//4,len(triples)//2,
                                              3*len(triples)//4,len(triples)-1})]
    stats=Counter()
    for T in triples:
        if monotonic()-clock>265:
            break
        Q=(p,*T)
        F=branch(Q)
        with Solver(name='g4',bootstrap_with=F,with_proof=True) as s:
            ans=solve(s,3 if p==19 else 2)
            if ans is True:
                verify(s.get_model(),Q)
                raise SystemExit
            if ans is False:
                steps=rup(F,s.get_proof(),10)
                stats['checked' if steps is not None else 'unchecked']+=1
                print("UNSAT",Q,"RUP steps",steps,flush=True)
            else:
                stats['unknown']+=1
    print("p",p,"tested",sum(stats.values()),"of",comb(25-p,3),dict(stats),
          "elapsed",round(monotonic()-clock,1),flush=True)
    if monotonic()-clock>265:
        break
```
