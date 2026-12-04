```python
from threading import Timer
from time import monotonic
from pysat.solvers import Solver
from pysat.card import CardEnc, EncType

def search(q, s, p, h, seconds):
    m = 2*q+s-p-h
    n = p+m+h
    assert 0 < m <= q
    F, nv = [[1]], 1
    def var():
        nonlocal nv
        nv += 1
        return nv
    def add(*xs):
        if 1 not in xs:
            F.append([x for x in xs if x != -1])
    def rows(z):
        W = [[1]+[var() for _ in range(m)] for _ in range(z)]
        for a in W:
            for j in range(2,m+1):
                add(-a[j],a[j-1])
        add(*[-a[1] for a in W])
        return W
    T,U = rows(p), rows(h)
    def ge(a,x):
        return 1 if x<=0 else -1 if x>m else a[x]
    E = [[-1]*n for _ in range(n)]
    same = [0]*p+[1]*m+[2]*h
    for i in range(n):
        for j in range(i+1,n):
            if same[i]==same[j]:
                e=1
            elif same[i]==0 and same[j]==2:
                e=var()
                for x in range(m+1):
                    add(e,ge(T[i],x+1),ge(U[n-1-j],m-x))
                    add(-e,-ge(T[i],x),-ge(U[n-1-j],m-x))
            elif i<p:
                e=ge(T[i],j-p+1)
            else:
                e=ge(U[n-1-j],p+m-i)
            E[i][j]=e

    # A red neighbourhood is a blue clique in this triangle-free
    # compact graph. Encode its degree bound directly on incident edges.
    for i in range(n):
        incident=[-E[min(i,j)][max(i,j)] for j in range(n) if same[i]!=same[j]]
        if len(incident)>q:
            enc=CardEnc.atmost(incident,bound=q,top_id=nv,encoding=EncType.seqcounter)
            nv=max(nv,enc.nv)
            F.extend(enc.clauses)

    # Outward prefix states. X[a] means a prefix of length 2a+1
    # ends at i, all its other vertices outside [i,j]. Y[b] is the
    # corresponding length-2b prefix ending at j. Only X may start.
    starts=(0,p,p+m)
    ends=(p-1,p+m-1,n-1)
    X,Y={},{}
    def states(cap):
        z=[1]+[var() for _ in range(cap)]
        for a in range(2,len(z)):
            add(-z[a],z[a-1])
        return z
    def at(z,t):
        return z[t] if t<len(z) else -1
    for gap in range(n-1,-1,-1):
        for i in range(n-gap):
            j=i+gap
            runL=min(j,ends[same[i]])-i+1
            runR=j-max(i,starts[same[j]])+1
            x=states(min(i,n-1-j,(q-runL)//2))
            y=states(min(i,n-j,(q+1-runR)//2))
            X[i,j],Y[i,j]=x,y
            if j+1<n:
                prev=X[i,j+1]
                for a in range(1,len(prev)):
                    add(-prev[a],at(x,a))
                prev=Y[i,j+1]
                for b in range(1,len(prev)):
                    add(-prev[b],-E[i][j+1],at(x,b))
            if i:
                prev=Y[i-1,j]
                for b in range(1,len(prev)):
                    add(-prev[b],at(y,b))
                prev=X[i-1,j]
                for a in range(len(prev)):
                    add(-prev[a],-E[i-1][j],at(y,a+1))
    with Solver(name='cadical195',bootstrap_with=F) as solver:
        solver.conf_budget(max(10000,int(7000*seconds)))
        result=solver.solve_limited()
        if result is not True:
            return result,None
        pos=set(solver.get_model())
    return True,tuple(tuple(sum(v in pos for v in a[1:]) for a in W) for W in (T,U))

def certificate(q,s,p,h,t,u,k):
    n=(k-1)*q+s
    def blue(i,j):
        if j<p or i>=n-h: return True
        if i<p and j>=n-h: return t[i]+u[n-1-j]<2*q+s-p-h
        if i<p: return j-p<t[i]
        if j>=n-h: return n-h-i<=u[n-1-j]
        return j-i<q
    B=[[i<j and blue(i,j) for j in range(n)] for i in range(n)]
    pred=[[i for i in range(j) if not B[i][j]] for j in range(n)]
    cycles=0
    for a in range(n-k+1):
        W=[int(i==a) for i in range(n)]
        for _ in range(k-1):
            W=[sum(W[i] for i in col) for col in pred]
        cycles+=sum(W[j] for j in range(a+k-1,n) if not B[a][j])
    L=R=[1]*n
    score=1
    for gap in range(1,n):
        E=[B[i][i+gap] for i in range(n-gap)]
        L,R=([max(x,e*(1+y)) for x,y,e in zip(L,R[1:],E)],
             [max(y,e*(1+x)) for x,y,e in zip(L,R[1:],E)])
        score=max(score,L[-1])
    return n,cycles,score

# The periodic B-1 control has min(u)=1, not 0, in its original
# right cap. Absorb one middle vertex on the right before imposing
# maximality. It is not necessary to guess another SAT model for it.
for q in (5,7,9,11):
    r=(q-1)//2
    p,h=2*r+1,2*r
    t=(0,r+1)*r+(0,)
    u=(0,r+1)*(r-1)+(0,min(q-1,2*q+r-p-h))
    print("normalized control",q,p,h,[certificate(q,r,p,h,t,u,k) for k in (3,7)],
          flush=True)
    res,tu=search(q,r,p,h,2)
    print("control SAT",q,res,flush=True)
    if res is True:
        checks=[certificate(q,r,p,h,*tu,k) for k in (3,7)]
        assert all(z[1:]==(0,q) for z in checks),checks

start=monotonic()
remaining={16:[(14,12),(14,13)],
           17:[(13,14),(14,13),(15,12),(13,15),(14,14),(15,13),
               (14,15),(15,14),(16,13),(15,15),(16,14)],
           18:[(14,13),(13,15),(14,14),(15,13),(16,12),(13,16),
               (14,15),(15,14),(16,13),(17,12),(14,16),(15,15),
               (16,14),(17,13),(15,16),(16,15),(17,14),(16,16),(17,15),(17,16)]}
for q,profiles in remaining.items():
    s=(q+1)//2
    for p,h in profiles:
        if monotonic()-start>210:
            raise SystemExit
        res,tu=search(q,s,p,h,8 if q==16 else 3)
        print("target q,p,h,status",q,p,h,{True:"SAT",False:"UNSAT",None:"UNKNOWN"}[res],
              flush=True)
        if res is True:
            certs=[certificate(q,s,p,h,*tu,k) for k in (3,4,7)]
            print("model",tu,"k3_4_7_N_redMC_P",certs,flush=True)
            assert all(z[1]==0 and z[2]<=q for z in certs)
            raise SystemExit
```
