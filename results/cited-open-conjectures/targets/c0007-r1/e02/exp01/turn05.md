```python
from itertools import combinations, combinations_with_replacement
from math import comb
from time import monotonic
from threading import Timer
from pysat.card import CardEnc, EncType
from pysat.solvers import Solver

start = monotonic()

# Search all ordered skeletons on m vertices and all positive bag sizes
# summing to n. A bag is a consecutive blue clique; each pair of bags
# has one unrestricted cross color. Splitting a bag preserves the graph.
def bag_formula(n,m):
    E = {p:v for v,p in enumerate(combinations(range(m),2),1)}
    top = len(E)
    W = {}
    C = []
    for i in range(m):
        for a in range(2,min(5,n-m+1)+1):
            top += 1
            W[i,a] = top
            if a>2:
                C.append([-top,W[i,a-1]])
    enc = CardEnc.equals(list(W.values()),bound=n-m,top_id=top,encoding=EncType.seqcounter)
    C.extend(enc.clauses)
    C.extend([E[p] for p in combinations(A,2)] for A in combinations(range(m),5))

    # A nondecreasing six-tuple of bags is realizable iff every bag
    # supplies its multiplicity. Forbid exactly its five traversal edges.
    for T in combinations_with_replacement(range(m),6):
        multiplicities = {i:T.count(i) for i in set(T)}
        if any(a>1 and (i,a) not in W for i,a in multiplicities.items()):
            continue
        a,b,c,d,e,f = T
        path = ((a,f),(b,f),(b,e),(c,e),(c,d))
        cross = {E[p] for p in path if p[0]!=p[1]}
        C.append([-v for v in sorted(cross)]+
                 [-W[i,t] for i,t in multiplicities.items() if t>1])
    # Three vertices of a bag and any three of its blue neighbors all
    # on one side contain a blue ordered K3,3, hence the specified AP6.
    # This also follows from the tuple clauses; these small cardinality
    # constraints propagate without first choosing a particular triple.
    top = max(top,enc.nv)
    for i in range(m):
        if (i,3) not in W:
            continue
        for side in (range(i),range(i+1,m)):
            lits = [E[min(i,j),max(i,j)] for j in side]
            if len(lits)<=2: continue
            card = CardEnc.atmost(lits,bound=2,top_id=top,encoding=EncType.seqcounter)
            top = card.nv
            C.extend([-W[i,3],*cl] for cl in card.clauses)
    return E,W,C

def audit(n,mask):
    red = {p for t,p in enumerate(combinations(range(n),2)) if mask>>t&1}
    K = sum(all(p in red for p in combinations(A,2)) for A in combinations(range(n),5))
    P = sum(all(p not in red for p in ((a,f),(b,f),(b,e),(c,e),(c,d)))
            for a,b,c,d,e,f in combinations(range(n),6))
    print("DIRECT",n,hex(mask),"red K5",K,"/",comb(n,5),
          "blue AP6",P,"/",comb(n,6),flush=True)
    assert K==0 and P==0

def run(n,m,seconds):
    E,W,C = bag_formula(n,m)
    print("BAG INSTANCE",n,m,"clauses",len(C),flush=True)
    with Solver(name="g4",bootstrap_with=C,with_proof=True) as S:
        S.set_phases([-v for v in E.values()]+[v if a==2 else -v for (i,a),v in W.items()])
        timer = Timer(max(.05,min(seconds,start+275-monotonic())),S.interrupt)
        timer.start()
        try:
            ans = S.solve_limited(expect_interrupt=True)
        finally:
            timer.cancel()
            timer.join()
        print("result",n,m,ans,"conflicts",S.accum_stats()["conflicts"],
              "elapsed",round(monotonic()-start,1),flush=True)
        if ans is True:
            pos = set(S.get_model())
            sizes = [1+sum(v in pos for (j,a),v in W.items() if i==j) for i in range(m)]
            bag = [i for i,s in enumerate(sizes) for _ in range(s)]
            assert len(bag)==n
            mask = sum(1<<t for t,(a,b) in enumerate(combinations(bag,2))
                       if a!=b and E[a,b] not in pos)
            print("sizes",sizes,"blue skeleton",
                  [p for p,v in E.items() if v in pos],flush=True)
            audit(n,mask)
            return True,mask
        if ans is False and S.accum_stats()["conflicts"]<45000:
            proof = S.get_proof()
            with Solver(name="m22",bootstrap_with=C) as check:
                verified = False
                for line in proof:
                    if line.startswith("d"): continue
                    cl = list(map(int,line.split()))
                    assert cl.pop()==0
                    ok,_ = check.propagate(assumptions=[-x for x in cl])
                    if ok: break
                    if not cl:
                        verified = True
                        break
                    check.add_clause(cl)
                print("conditional RUP verified",verified,"records",len(proof),flush=True)
        return ans,None

model = None
for m,secs in ((9,12),(10,22),(11,34),(12,42),(14,43),(16,44),(19,40)):
    if monotonic()-start>252: break
    ans,model = run(25,m,secs)
    if ans is True: break

if model is not None:
    for m26,secs in ((m+1,36),(m+3,45)):
        if monotonic()-start>270: break
        ans26,_ = run(26,m26,secs)
        if ans26 is True: break
```
