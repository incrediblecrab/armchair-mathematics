```python
from itertools import combinations as C, chain
from threading import Timer
from time import monotonic
from collections import Counter
from pysat.solvers import Solver
from pysat.card import CardEnc, EncType

begin = monotonic()

def limited(s, sec):
    t = Timer(sec, s.interrupt)
    t.daemon = True
    t.start()
    try:
        return s.solve_limited(expect_interrupt=True)
    finally:
        t.cancel()
        t.join()
        s.clear_interrupt()

def rup(F, proof, sec):
    end = monotonic() + sec
    with Solver(name='m22', bootstrap_with=F) as s:
        n = 0
        for line in chain(proof, ['0']):
            if line.startswith('d'):
                continue
            if n % 128 == 0 and monotonic() > end:
                return None
            row = list(map(int, line.split()))
            assert row[-1] == 0
            c = row[:-1]
            if s.propagate(assumptions=[-v for v in c])[0]:
                return None
            n += 1
            if not c:
                return n
            s.add_clause(c)

# p=18: 13 nonstarts B, four starts S, eight suffix vertices U.
# For ANY red four-clique Q in U, every b in B hits Q in blue.
# Vertices hitting only qi form a blue clique (common red neighbours
# of the other three gates), hence at most three of them belong to B.
# Thus B--Q needs >=14 edges, and B--(U\Q) needs >=4*3: total >=26.
# At equality exactly one b hits two gates, and all four singleton
# groups have size three. The four remaining suffix columns have degree 3.
# The unique start paired with qi and the three singletons form, with qi,
# a blue K5; no further vertex can hit only qi.
print("p=18: necessary B--U cut range 26..28; testing equality at 26",flush=True)

V = tuple(range(25))
B = V[:13]
S = V[13:17]
Q = V[17:21]
X = V[21:]
U = Q+X
groups = [B[3*i:3*i+3] for i in range(4)]
E = {ij:i for i,ij in enumerate(C(V,2),1)}
def edge(a,b):
    return E[min(a,b),max(a,b)]

def abstract(p):
    # Abstract labels: gates 0,1 are the two double-hit gates. Up to
    # renaming gates, p is either gate 0 or gate 2. No vertex order is
    # imposed in this relaxation; all red K5 clauses are retained.
    F = [[-E[ij] for ij in C(T,2)] for T in C(V,5)]
    top = len(E)
    def cap(lits,k):
        nonlocal top
        if len(lits)>k:
            cnf=CardEnc.atmost(lits,bound=k,top_id=top,encoding=EncType.seqcounter)
            top=max(top,cnf.nv)
            F.extend(cnf.clauses)
    def fix(a,b,red):
        F.append([edge(a,b) if red else -edge(a,b)])
    for i,qi in enumerate(Q):
        for j,G in enumerate(groups):
            for b in (*G,S[j]):
                fix(b,qi,j!=i)
        fix(B[-1],qi,i>=2)
        for a,b in C((*groups[i],S[i],qi),2):
            fix(a,b,False)
    for a,b in C(Q,2):
        fix(a,b,True)
    for x in X:
        col=[edge(b,x) for b in B]
        cap(col,10)
        cap([-v for v in col],3)
        cap([edge(q,x) for q in Q],2)
        cap([-edge(a,x) for a in S],1)
    # Symmetry of the relaxed problem: sort X by its Q-neighbourhood
    # word, and each triple separately by its X-neighbourhood word.
    # Do NOT use these conventions as physical vertex orders.
    def word(v,neigh):
        return [edge(v,u) for u in neigh]
    def forbid_greater(a,b):
        for x in range(1<<len(a)):
            for y in range(x):
                F.append([(-v if (x>>i)&1 else v) for i,v in enumerate(a)]
                         +[(-v if (y>>i)&1 else v) for i,v in enumerate(b)])
    for x,y in zip(X,X[1:]):
        forbid_greater(word(x,Q),word(y,Q))
    for G in groups:
        for a,b in zip(G,G[1:]):
            forbid_greater(word(a,X),word(b,X))
    for T in C([u for u in U if u!=p],4):
        F.append([-E[ij] for ij in C(T,2)])
    for T in C(B,4):
        F.append([E[ij] for ij in C(T,2)])  # no blue K4 on nonstarts
    for T in C(U,5):
        F.append([E[ij] for ij in C(T,2)])  # largest has a blue B-neighbour
    # Any ordered AP4-free b-set has at most 2b-3 blue edges: every edge
    # is first in its column or shortest in its row, and an edge in the
    # earliest occupied column belongs to both classes.
    cap([-E[ij] for ij in C(B,2)],2*len(B)-3)
    # Intersection bounds for low columns. A red pair of degree-3
    # columns has disjoint blue sets (common red B size <=7);
    # three degree-3 columns cannot form a red triangle (cap 3).
    low = (*Q[2:],*X)
    for u,v in C(low,2):
        for b in B:
            F.append([-edge(u,v),edge(b,u),edge(b,v)])
    for u,v,w in C(low,3):
        F.append([-edge(u,v),-edge(u,w),-edge(v,w)])
    return F

def physical_order(red,p,sec):
    # Fix the graph, not its order. Lazily add clauses that forbid each
    # observed bad ordered copy in ALL orders with its chain comparisons.
    end = monotonic()+sec
    P=B+S
    before={}
    nv=0
    F=[]
    for block in (P,U):
        for a,b in C(block,2):
            nv+=1
            before[a,b],before[b,a]=nv,-nv
        for a,b,c in C(block,3):
            x,y,z=before[a,b],before[b,c],before[a,c]
            F.extend(([-x,-y,z],[x,y,-z]))
    F.extend([before[p,u]] for u in U if u!=p)
    def r(a,b):
        return edge(a,b) in red
    for i,q in enumerate(Q):
        for b in P:
            if b!=S[i] and not r(b,q):
                F.append([before[S[i],b]])
    clauses=0
    with Solver(name='g4',bootstrap_with=F) as s:
        while monotonic()<end:
            ans=limited(s,min(3,end-monotonic()+0.01))
            if ans is not True:
                return ('no order (solver)' if ans is False else 'unknown',clauses)
            pos=set(v for v in s.get_model() if v>0)
            blocks=[sorted(T,key=lambda b:sum(before[a,b] in pos if before[a,b]>0
                              else -before[a,b] not in pos for a in T if a!=b))
                    for T in (P,U)]
            order=blocks[0]+blocks[1]
            cuts=set()
            def cut(T):
                cuts.add(tuple(-before[a,b] for a,b in zip(T,T[1:]) if (a,b) in before))
            for a,b,c,d in C(blocks[0],4):
                if a in B and not (r(a,d) or r(b,d) or r(b,c)):
                    cut((a,b,c,d))
            for a,b,c,d,e,f in C(order,6):
                if not (r(a,f) or r(b,f) or r(b,e) or r(c,e) or r(c,d)):
                    cut((a,b,c,d,e,f))
                    if len(cuts)>=350:
                        break
            if not cuts:
                k=sum(all(r(a,b) for a,b in C(T,2)) for T in C(order,5))
                h=sum(not any(r(i,j) for i,j in ((a,f),(b,f),(b,e),(c,e),(c,d)))
                      for a,b,c,d,e,f in C(order,6))
                assert (k,h)==(0,0)
                mask=sum(1<<i for i,(a,b) in enumerate(C(order,2)) if r(a,b))
                print("FULL 25-VERTEX WITNESS",hex(mask),"K5",k,"AP6",h,flush=True)
                return 'witness',clauses
            for c in sorted(cuts):
                s.add_clause(list(c))
            clauses+=len(cuts)
    return 'unknown',clauses

for p in (Q[0],Q[2]):
    F=abstract(p)
    role='double-hit' if p==Q[0] else 'single-group'
    with Solver(name='g4',bootstrap_with=F,with_proof=True) as s:
        ans=limited(s,20)
        if ans is False:
            print(role,"abstract UNSAT; checked RUP additions",
                  rup(F,s.get_proof(),30),flush=True)
            continue
        if ans is None:
            print(role,"abstract unknown",flush=True)
            continue
        red={v for v in s.get_model() if 0<v<=len(E)}
    counts=Counter()
    for trial in range(8):
        if monotonic()-begin>253:
            break
        status,cuts=physical_order(red,p,7)
        counts[status]+=1
        print(role,"relaxed model",trial,"order test",status,"cuts",cuts,flush=True)
        if status=='witness':
            raise SystemExit
        # Seek a different cross-incidence structure. This is sampling,
        # not a proof of exclusion for any untested abstract colouring.
        F.append([(-edge(b,x) if edge(b,x) in red else edge(b,x))
                  for b in B for x in X])
        with Solver(name='g4',bootstrap_with=F) as s:
            if limited(s,4) is not True:
                break
            red={v for v in s.get_model() if 0<v<=len(E)}
    print(role,"order-test totals",dict(counts),flush=True)
```
