```python
from itertools import combinations
from threading import Timer
from time import monotonic
from collections import Counter
import networkx as nx
from pysat.card import CardEnc, EncType
from pysat.formula import IDPool
from pysat.solvers import Solver

# Independent final check. Use actual rectangle memberships, not turn 4's
# profile tables, Hall/envelope filters, or mixed-block perfect matchings.
# Check any UNSAT proof by reverse unit propagation in a different engine.
reps = [
    ((3,1,20,12,48,192,128,320,256),6,3),
    ((3,1,2,12,20,160,96,64,384),3,4),
    ((3,1,2,20,12,16,160,96,384),4,4),
    ((3,1,2,20,12,16,160,96,384),1,1),
]
def build(F,a,b):
    pool=IDPool()
    new=pool.id
    C=[]
    def card(xs,k,rel):
        n=len(xs)
        if rel=='eq':
            card(xs,k,'ge'); card(xs,k,'le'); return
        if rel=='ge':
            xs=[-x for x in xs]; k=n-k
        if k>=n:return
        if k<0:C.append([]);return
        if k==0:C.extend([[-x] for x in xs]);return
        C.extend(CardEnc.atmost(xs,k,vpool=pool,encoding=EncType.seqcounter).clauses)
    def OR(xs):
        z=new()
        C.extend([[-x,z] for x in xs]); C.append([-z]+xs)
        return z
    def AND(x,y):
        z=new()
        C.extend(([-z,x],[-z,y],[-x,-y,z]))
        return z
    def lex(xs,ys):
        pref=None
        for x,y in zip(xs,ys):
            guard=[] if pref is None else [-pref]
            C.append(guard+[-x,y])
            z=new()
            C.extend((guard+[x,y,z],guard+[-x,-y,z]))
            pref=z

    FT=tuple(sum(1<<i for i in range(9) if F[i]>>j&1) for j in range(9))
    B=(F,FT)
    H=[list(F),list(FT)]; H[0][a]|=1<<b; H[1][b]|=1<<a
    G=nx.Graph()
    G.add_nodes_from(range(18))
    E=[(i,j) for i in range(9) for j in range(9) if F[i]>>j&1]
    G.add_edges_from((i,9+j) for i,j in E)
    X=[[[new() for j in range(8)] for i in range(9)] for s in range(2)]
    for s in range(2):
        Xs=X[s]
        dem=[5-m.bit_count() for m in H[s]]
        for i in range(9):card(Xs[i],dem[i],'eq')
        for j in range(8):card([row[j] for row in Xs],3+int(j>=3),'eq')
        # Inactive lows permute independently. Active lows may only
        # permute simultaneously, so sort their columns in one block.
        for j in ([0,1] if s==0 else [])+[3,4,5,6]:
            lex([r[j] for r in Xs],[r[j+1] for r in Xs])
        # Exact BASE expansion on subsets of just high lines.
        for I in range(1,512):
            ii=[i for i in range(9) if I>>i&1]
            N=0
            for i in ii:N|=B[s][i]
            k=len(ii)+3-N.bit_count()
            if k>max(dem[i] for i in ii):
                card([OR([Xs[i][j] for i in ii]) for j in range(8)],k,'ge')
        # An inactive low subset of order d has no low neighbors and
        # therefore needs d+3 distinct high neighbors.
        for d in range(2,6):
            for jj in combinations(range(3,8),d):
                card([OR([Xs[i][j] for j in jj]) for i in range(9)],d+3,'ge')

    rect={}
    for x,y in E:
        U=[[new() for i in range(17)] for s in range(2)]
        rect[x,y]=U
        C.extend(([U[0][x]],[U[1][y]]))
        card(U[0]+U[1],15,'eq')
        G.remove_edge(x,9+y)
        K0=nx.node_connected_component(G,x);K1=nx.node_connected_component(G,9+y)
        G.add_edge(x,9+y)
        for s,K in enumerate((K0,K1)):
            k=max(4,1+len(K)+2*sum(G.degree(v)==1 for v in K))
            card(U[s],k,'ge')
        for i,j in E+[(a,b)]:
            if (i,j)!=(x,y):C.append([-U[0][i],-U[1][j]])
        for j in range(3):C.append([-U[0][9+j],-U[1][9+j]])
        for s in range(2):
            # In the BASE, all columns outside the opposite side must
            # be hit: there are t+2 of them and only one neighbor inside.
            # Thus every unselected vertex needs a selected base neighbor.
            cover=[[] for i in range(17)]
            for i in range(9):
                cover[i]=[U[1-s][j] for j in range(9) if B[s][i]>>j&1]
                for j in range(8):
                    C.append([-U[s][i],-U[1-s][9+j],-X[s][i][j]])
                    cover[i].append(AND(U[1-s][9+j],X[s][i][j]))
                    cover[9+j].append(AND(U[1-s][i],X[1-s][i][j]))
            for j in range(3):cover[9+j].append(U[1-s][9+j])
            for i in range(17):C.append([U[s][i]]+cover[i])
            # Selected low vertices can hit at most 9-c high vertices
            # and one low vertex per selected active. If nonempty,
            # expansion gives c + (# selected inactive) <= 6.
            trigger=OR(U[s][9:])
            guarded=CardEnc.atmost(U[1-s][:9]+U[s][12:],6,
                                   vpool=pool,encoding=EncType.seqcounter).clauses
            C.extend([[-trigger]+cl for cl in guarded])
        for e,V in rect.items():
            if e==(x,y):continue
            for s in range(2):
                if e[s]==(x,y)[s]:
                    C.extend([[-i,-j] for i,j in zip(U[1-s],V[1-s])])
    return C,pool.top

def verify(C,proof,deadline):
    # Keeping deleted clauses only strengthens the propagator; all
    # clauses retained are input or have already passed a RUP check.
    count=0
    with Solver(name='m22',bootstrap_with=C) as ch:
        for line in proof:
            if line.startswith('d'):continue
            cl=list(map(int,line.split()))
            assert cl.pop()==0
            if ch.propagate(assumptions=[-i for i in cl])[0]:
                return ("not RUP",count,len(cl))
            ch.add_clause(cl)
            count+=1
            if not cl:return ("checked empty clause",count)
            if count%512==0 and monotonic()>deadline:return ("check timeout",count)
        if not ch.propagate()[0]:return ("checked final root contradiction",count)
        return ("incomplete proof",count)

for h,(F,a,b) in enumerate(reps,1):
    start=monotonic()
    C,n=build(F,a,b)
    print("orbit",h,"vars",n,"clauses",len(C),flush=True)
    with Solver(name='g4',bootstrap_with=C,with_proof=True) as s:
        timer=Timer(41,s.interrupt);timer.start()
        try:res=s.solve_limited(expect_interrupt=True)
        finally:timer.cancel();timer.join()
        print("SAT result",res,"conflicts",s.accum_stats()["conflicts"],flush=True)
        proof=s.get_proof() if res is False else None
    if proof is not None:
        print("proof lines",len(proof),"verification",verify(C,proof,start+63),flush=True)
    print("elapsed",round(monotonic()-start,2),flush=True)
```
