```python
from itertools import combinations, permutations
from time import monotonic
from hashlib import sha256
from pysat.solvers import Solver
from pysat.card import CardEnc, EncType

# Stronger improving exchanges. A step i->h on X is witnessed by a Y-tail j
# with i->succ(j), j->succ(h). Forbid EVERY step-cycle whose X-tails occur
# in reverse cyclic order. In a shortest such cycle the Y-witnesses are
# distinct: if steps a,b share a witness, shortcut a to the endpoint of b.
# On distinct witnesses, index the X-tails by step order, and let pi be the
# cyclic order of their witnesses on Y. After cutting at all these tails,
# two replacement segments send X-tail a to X-tail pi(a)+1-1 = pi(a).
# This visits all tails and all intact segments, hence is a Hamilton cycle.
for m in range(2,8):
    for order in permutations(range(1,m)):
        Y=(0,)+order
        pi=dict(zip(Y,Y[1:]+Y[:1]))
        f={(0,a):(1,pi[a]) for a in range(m)}
        f.update({(1,a):(0,a) for a in range(m)})
        x=(0,0); seen=set()
        while x not in seen:
            seen.add(x);x=f[x]
        assert len(seen)==2*m and x==(0,0)

def pair(P,Q,limit=15):
    A=tuple(range(P));B=tuple(range(P,P+Q)); n=P+Q
    nxt=A[1:]+A[:1]+B[1:]+B[:1]; prv=A[-1:]+A[:-1]+B[-1:]+B[:-1]
    def e(i,j):return 1+i*n+j
    top=n*n
    def var():
        nonlocal top
        top+=1;return top
    S=Solver(name="cadical195");add=S.add_clause
    miss=[[0]*n for _ in range(n)]
    for i,j in combinations(range(n),2):
        a,b,z=e(i,j),e(j,i),var()
        miss[i][j]=miss[j][i]=z
        add([a,b,z]);add([-a,-b]);add([-a,-z]);add([-b,-z])
    for i,j,l in combinations(range(n),3):
        a,b,c=miss[i][j],miss[j][l],miss[i][l]
        add([-a,-b,c]);add([-a,-c,b]);add([-b,-c,a])
    for i in range(n):
        en=CardEnc.atmost([x for x in miss[i] if x],7,top_id=top,encoding=EncType.seqcounter)
        top=max(top,en.nv)
        for cl in en:add(cl)
        add([e(i,nxt[i])])
    for i in A:
        for j in B:add([-e(i,nxt[j]),-e(j,nxt[i])])
    def monotone(X,Y):
        N=len(X)
        T={(i,j):var() for i in X for j in X if i!=j}
        R={(i,j):var() for i,j in T}
        for (i,h),t in T.items():
            for j in Y:add([-e(i,nxt[j]),-e(j,nxt[h]),t])
            add([-t,R[i,h]])
            add([-R[h,i],-t])
        for a in range(N):
            i=X[a]
            for d in range(2,N):
                j=X[(a-d)%N]
                for b in range(1,d):
                    g=X[(a-b)%N]
                    add([-R[i,g],-T[g,j],R[i,j]])
    monotone(A,B);monotone(B,A)
    H={(x,y):var() for X in (A,B) for x in X for y in X if x!=y}
    for x in range(n):add([H[nxt[x],x]])
    def endpoints(t):
        pats=[p for p in permutations(range(t))
              if all(b!=(a+1)%t for a,b in zip(p,p[1:]))]
        for X in (A,B):
            for cuts in combinations(X,t):
                ends=cuts[1:]+cuts[:1]
                for p in pats:
                    links=[(ends[a],nxt[cuts[b]]) for a,b in zip(p,p[1:])]
                    if any(i==j or nxt[j]==i for i,j in links):continue
                    add([-e(i,j) for i,j in links]+[H[nxt[cuts[p[0]]],ends[p[-1]]]])
    endpoints(3)
    D={(i,j):var() for X,Y in ((A,B),(B,A)) for i in X for j in Y}
    for X,Y in ((A,B),(B,A)):
        for i in X:
            for j in Y:
                for h in X:
                    if i!=h:add([-H[i,h],-e(h,j),D[i,j]])
        for t,x in enumerate(X):
            for d in range(3,P):
                last=X[(t+d-1)%len(X)]
                for j in Y:add([-e(last,x),-e(prv[x],j),-D[j,nxt[last]]])
    for i in A:
        for j in B:add([-D[i,j],-D[j,i]])
    def conj(a,b):
        z=var();add([-z,a]);add([-z,b]);add([-a,-b,z]);return z
    F=[[conj(e(x,y),e(nxt[x],prv[y])) for y in B] for x in A]
    R=[[conj(e(y,x),e(nxt[y],prv[x])) for y in B] for x in A]
    # The unrooted implications installed below are valid by rotation of
    # the mathematical instance, even though F[0][0] is unit in this solver.
    add([F[0][0]])
    pending={(i,j) for i in range(P) for j in range(Q)}
    log=sha256()
    def install(i,j):
        if (i,j) not in pending:return
        pending.remove((i,j));log.update(bytes((i,j)))
        for x in range(P):
            rr=R[(x+i)%P]
            for y in range(Q):add([-F[x][y],-rr[(y+j)%Q]])
    def key(ij):
        i,j=ij;a=min(i,P-i);b=min(j,Q-j)
        return a+b,max(a,b),i,j
    start=monotonic(); enlarged=False; sat=None
    for budget in (100,450,1800,8000,40000,200000,1000000):
        for i,j in sorted(pending,key=key):
            if (i,j) not in pending:continue
            if monotonic()-start>limit:break
            S.conf_budget(budget)
            res=S.solve_limited(assumptions=[R[i][j]])
            if res and not enlarged:
                endpoints(4);enlarged=True
                S.conf_budget(budget)
                res=S.solve_limited(assumptions=[R[i][j]])
            if res:
                sat=(i,j);break
            if res is False:
                install(i,j)
                if P==Q:install((-j)%P,(-i)%P)
        if not pending or sat or monotonic()-start>limit:break
    S.delete()
    return len(pending),sat,log.digest(),round(monotonic()-start,3)

begin=monotonic(); digest=sha256(); bad=[]; done=0
for total in (30,29,35,31,32,33,34,36,37,40):
    row=[]
    for p in range(3,total//2+1):
        if monotonic()-begin>263:break
        q=total-p
        left,sat,h,sec=pair(p,q,12 if total<35 else 17)
        if left:bad.append((p,q,left,sat))
        else:digest.update(bytes((p,q))+h);done+=1
        row.append((p,left,sec))
    print("sum",total,"(shorter length, unresolved displacements, solve seconds)",row,
          "cumulative seconds",round(monotonic()-begin,1),flush=True)
    if monotonic()-begin>263:break
print("complete types",done,"manifest",digest.hexdigest(),"incomplete tried types",bad)
```
