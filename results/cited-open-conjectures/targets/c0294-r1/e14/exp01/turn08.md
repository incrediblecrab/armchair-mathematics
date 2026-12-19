```python
from itertools import combinations
from time import monotonic
from pysat.solvers import Solver

def probe(P,Q,cap,seconds=12):
    n=P+Q
    A=list(range(P)); B=list(range(P,n))
    succ=A[1:]+A[:1]+B[1:]+B[:1]
    pred=A[-1:]+A[:-1]+B[-1:]+B[:-1]
    s=Solver(name="cadical195")
    add=s.add_clause
    def e(i,j): return i*n+j+1
    v=n*n
    def fresh():
        nonlocal v
        v+=1
        return v
    # Five actual colors, with the appropriate per-class upper bound even
    # when this pair is only part of the full factor.
    from pysat.card import CardEnc,EncType
    col=[[fresh() for _ in range(5)] for i in range(n)]
    for row in col:
        add(row)
        for x,y in combinations(row,2): add([-x,-y])
    add([col[0][0]]); add([col[1][1]])
    for c in range(5):
        cn=CardEnc.atmost([row[c] for row in col],cap,top_id=v,encoding=EncType.seqcounter)
        v=max(v,cn.nv)
        for cl in cn: add(cl)
    for i,j in combinations(range(n),2):
        z=fresh()
        u,w=e(i,j),e(j,i)
        add([u,w,z]);add([-u,-w]);add([-z,-u]);add([-z,-w])
        for c,d in zip(col[i],col[j]):
            add([-c,-d,z]);add([-c,d,-z])
    for i in range(n): add([e(i,succ[i])])
    for X,Y in ((A,B),(B,A)):
        for t in range(len(X)):
            i=X[t]
            for j in Y:
                add([-e(i,succ[j]),-e(j,succ[i])])
                for h in range(3,min(P,Q)):
                    last=X[(t+h-1)%len(X)]
                    add([-e(last,i),-e(pred[i],succ[j]),-e(j,succ[last])])

    # Exact reachability lower encoding: disallow EVERY Hamilton interleaving
    # preserving the cyclic order on each factor cycle. Anchor its start at
    # A[0]; enumerate the vertex of B encountered first. Only two possible
    # last colors of path (A/B, not the five graph colors).
    for t in range(Q):
        Y=B[t:]+B[:t]
        RA={(i,j):fresh() for i in range(1,P+1) for j in range(Q+1)}
        RB={(i,j):fresh() for i in range(1,P+1) for j in range(1,Q+1)}
        add([RA[1,0]])
        for i in range(1,P+1):
            for j in range(Q+1):
                u=RA[i,j]
                if i<P: add([-u,RA[i+1,j]])
                if j<Q: add([-u,-e(A[i-1],Y[j]),RB[i,j+1]])
                if j:
                    u=RB[i,j]
                    if j<Q: add([-u,RB[i,j+1]])
                    if i<P: add([-u,-e(Y[j-1],A[i]),RA[i+1,j]])
        add([-RA[P,Q]])  # A[-1] -> A[0] is fixed
        add([-RB[P,Q],-e(Y[-1],A[0])])
    # Both directions bad. Root the first; solve separately for the position
    # of the other to avoid an expensive unrooted disjunction.
    add([e(A[0],B[0])]); add([e(A[1],B[-1])])
    counts={True:0,False:0,None:0}
    start=monotonic()
    for i in A:
        for j in B:
            s.conf_budget(18000)
            res=s.solve_limited(assumptions=[e(j,i),e(succ[j],pred[i])])
            counts[res]+=1
            if res:
                M=set(s.get_model())
                print("SAT residual",P,Q, "reverse positions",i,j-P,
                      "colors",''.join(str(next(d for d,u in enumerate(row) if u in M)) for row in col),
                      "cross rows",[''.join('>' if e(x,y) in M else '<' if e(y,x) in M else '.'
                                            for y in B) for x in A],flush=True)
                break
            if monotonic()-start>seconds: break
        if counts[True] or monotonic()-start>seconds: break
    print("pair",P,Q,"cap",cap,"rooted opposite positions (SAT,UNSAT,unknown)",
          (counts[True],counts[False],counts[None]),"of",P*Q,"sec",round(monotonic()-start,2),flush=True)
    s.delete()

for p,q in ((3,3),(3,4),(3,12),(4,7),(6,9),(3,27),(10,10),(10,30),(20,20)):
    probe(p,q,8 if p+q>35 else 7 if p+q>30 else 6)
```
