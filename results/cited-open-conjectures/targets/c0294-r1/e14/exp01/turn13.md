```python
from itertools import combinations, permutations
from time import monotonic
from pysat.solvers import Solver
from pysat.card import CardEnc, EncType

def probe(P,Q,k,seconds):
    n=P+Q
    A=tuple(range(P)); B=tuple(range(P,n))
    succ=A[1:]+A[:1]+B[1:]+B[:1]
    pred=A[-1:]+A[:-1]+B[-1:]+B[:-1]
    def e(i,j): return 1+i*n+j
    top=n*n
    def fresh():
        nonlocal top
        top+=1
        return top
    s=Solver(name="cadical195")
    add=s.add_clause
    m=[[0]*n for _ in range(n)]
    for i,j in combinations(range(n),2):
        a,b,z=e(i,j),e(j,i),fresh()
        m[i][j]=m[j][i]=z
        add([a,b,z]);add([-a,-b]);add([-a,-z]);add([-b,-z])
    for i,j,l in combinations(range(n),3):
        a,b,c=m[i][j],m[i][l],m[j][l]
        add([-a,-b,c]);add([-a,-c,b]);add([-b,-c,a])
    for i in range(n):
        enc=CardEnc.atmost([z for z in m[i] if z],k-1,top_id=top,encoding=EncType.seqcounter)
        top=max(top,enc.nv)
        for cl in enc: add(cl)
        add([e(i,succ[i])])

    def endpoints(X):
        N=len(X)
        H={(x,y):fresh() for x in X for y in X if x!=y}
        for x in X: add([H[succ[x],x]])
        for t in (2,3,4):
            pats=[p for p in permutations(range(t))
                  if all(b!=(a+1)%t for a,b in zip(p,p[1:]))]
            for cuts in combinations(X,t):
                ends=cuts[1:]+cuts[:1]
                for p in pats:
                    links=[(ends[a],succ[cuts[b]]) for a,b in zip(p,p[1:])]
                    if any(i==j or succ[j]==i for i,j in links): continue
                    add([-e(i,j) for i,j in links]+[H[succ[cuts[p[0]]],ends[p[-1]]]])
        return H
    def bridge(X,Y,H):
        D={(x,y):fresh() for x in X for y in Y}
        for (x,y),z in D.items():
            for h in X:
                if h!=x: add([-H[x,h],-e(h,y),z])
        return D
    DA=bridge(A,B,endpoints(A)); DB=bridge(B,A,endpoints(B))
    for i in A:
        for j in B:
            add([-DA[i,j],-DB[j,i]])
            add([-e(i,succ[j]),-e(j,succ[i])])
    for X,Y,D in ((A,B,DB),(B,A,DA)):
        for t,x in enumerate(X):
            for h in range(3,min(P,Q)):
                last=X[(t+h-1)%len(X)]
                for j in Y:
                    add([-e(last,x),-e(pred[x],j),-D[j,succ[last]]])
    for i,h in combinations(A,2):
        f,r=fresh(),fresh()
        add([-f,-r])
        for j in B:
            add([-e(i,succ[j]),-e(j,succ[h]),f])
            add([-e(h,succ[j]),-e(j,succ[i]),r])
    def conj(a,b):
        z=fresh()
        add([-z,a]);add([-z,b]);add([-a,-b,z])
        return z
    F=[[conj(e(x,y),e(succ[x],pred[y])) for y in B] for x in A]
    R=[[conj(e(y,x),e(succ[y],pred[x])) for y in B] for x in A]
    # The base formula above is rotation invariant. Crucially, after proving
    # one displacement impossible, install its implication at EVERY origin.
    # Induction over the solved displacements makes each such clause valid.
    # If P=Q, swapping the two cycles also proves the transposed negative
    # displacement. The query always uses assumptions, not permanent roots.
    pending={(i,j) for i in range(P) for j in range(Q)}
    def key(ij):
        i,j=ij
        a=min(i,P-i); b=min(j,Q-j)
        return (a+b,max(a,b),i,j)
    def install(i,j):
        if (i,j) not in pending: return 0
        pending.remove((i,j))
        for x in range(P):
            row=R[(x+i)%P]
            for y in range(Q):
                add([-F[x][y],-row[(y+j)%Q]])
        return 1
    start=monotonic(); direct=images=unknown=0; residual=None
    for budget in (120,600,3000,15000,90000):
        before=len(pending)
        for i,j in sorted(pending,key=key):
            if (i,j) not in pending: continue
            if monotonic()-start>seconds: break
            s.conf_budget(budget)
            res=s.solve_limited(assumptions=[F[0][0],R[i][j]])
            if res is None:
                unknown+=1
            elif not res:
                direct+=install(i,j)
                if P==Q: images+=install((-j)%P,(-i)%P)
            else:
                residual=(i,j)
                break
        if not pending or residual or monotonic()-start>seconds: break
    print((P,Q,k),"root displacements certified",direct+images,"of",P*Q,
          "direct/swap",direct,images,"budget-limited calls",unknown,
          "first residual (not a graph obstruction)",residual,
          "unresolved sample",sorted(pending,key=key)[:6],
          "seconds",round(monotonic()-start,2),flush=True)
    s.delete()

for args in ((5,25,6,25),(10,20,6,32),(15,15,6,40),
             (8,27,7,35),(10,30,8,42),(20,20,8,60)):
    probe(*args)
```
