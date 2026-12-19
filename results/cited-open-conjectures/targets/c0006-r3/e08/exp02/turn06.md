```python
from itertools import product
from threading import Timer
from time import monotonic
from pysat.solvers import Solver

# At k=3 the middle has m=2q+s-p-h vertices. Truncating each blue
# threshold t,u to m does not change any cross-cap edge (t+u<m).
# In a maximal-cap profile m<=q, so the middle is a third blue clique.
def search(q,s,p,h,seconds):
    m=2*q+s-p-h
    assert 0<m<=q and 0<p<=q and 0<h<=q
    F=[[1]]
    nv=1
    def new():
        nonlocal nv
        nv+=1
        return nv
    def add(*cl):
        if 1 not in cl:
            F.append([x for x in cl if x!=-1])
    def conj(a,b):
        if a==-1 or b==-1 or a==-b: return -1
        if a==1 or a==b: return b
        if b==1: return a
        z=new()
        F.extend(([-z,a],[-z,b],[z,-a,-b]))
        return z
    def ge(row,x):
        return 1 if x<=0 else -1 if x>=len(row) else row[x]
    def make_rows(z):
        W=[[1]+[new() for _ in range(m)] for _ in range(z)]
        for row in W:
            for j in range(2,m+1): add(-row[j],row[j-1])
        add(*[-row[1] for row in W])
        return W
    T,U=make_rows(p),make_rows(h)

    def histogram(W):
        n=len(W)
        cols=[[1]*(n+1)]
        for j in range(1,m+1):
            # Insertion via comparator gates; every prefix cardinality is exact.
            a=[]
            for row in W:
                carry=row[j]
                for i,x in enumerate(a):
                    a[i],carry=-conj(-x,-carry),conj(x,carry)
                a.append(carry)
            z=[1]+a
            cols.append(z)
            for i in range(1,n+1):
                add(-z[i],cols[j-1][i])
                if i+j>q: add(-z[i])
        return cols
    HT,HU=histogram(T),histogram(U)
    def atleast(H,j,a):
        if a<=0: return 1
        if a>=len(H[0]): return -1
        if j<=0: return 1
        if j>=len(H): return -1
        return H[j][a]
    # Triangle-free on 2q+s vertices: every red degree <= q.
    # A left-cap row of threshold x has red degree
    # (m-x) + #{u>=m-x}; symmetric on the right.
    for A,H in ((T,HU),(U,HT)):
        for row in A:
            for x in range(m+1):
                add(-ge(row,x),ge(row,x+1),-atleast(H,m-x,q-m+x+1))
    # Middle vertex j has p-#(t>=j) + h-#(u>=m+1-j) red neighbours.
    for j in range(1,m+1):
        for a in range(p+2):
            b=p+h-q-a+1
            if 0<=b<=h+1:
                add(atleast(HT,j,a),atleast(HU,m+1-j,b))
    # All low-threshold rows together with compatible low columns form a clique.
    for x in range(m):
        for a in range(1,p+1):
            b=q+1-a
            if 1<=b<=h:
                add(atleast(HT,x+1,p-a+1),atleast(HU,m-x,h-b+1))
    n=p+m+h
    E=[[-1]*n for _ in range(n)]
    blocks=[(0,p)]*p+[(p,p+m)]*m+[(p+m,n)]*h
    for i in range(n):
        for j in range(i+1,n):
            if blocks[i]==blocks[j]:
                e=1
            elif i<p and j>=p+m:
                e=new()
                for x in range(m+1):
                    add(e,ge(T[i],x+1),ge(U[n-1-j],m-x))
                    add(-e,-ge(T[i],x),-ge(U[n-1-j],m-x))
            elif i<p:
                e=ge(T[i],j-p+1)
            else:
                e=ge(U[n-1-j],p+m-i)
            E[i][j]=e
    prev=[[1]*n for _ in range(n)]
    prev2=None
    for ell in range(2,q+2):
        left=(q+1-ell)%2==0
        cur=[[-1]*n for _ in range(n)]
        for w in range(ell,n+1):
            for i in range(n-w+1):
                j=i+w-1
                clique_run=(min(j+1,blocks[i][1])-i if left
                            else j-max(i,blocks[j][0])+1)
                if clique_run>=ell:
                    cur[i][j]=1
                    continue
                skip,tail=((cur[i][j-1],prev[i+1][j]) if left
                           else (cur[i+1][j],prev[i][j-1]))
                e=E[i][j]
                if ell==q+1:
                    add(-skip)
                    add(-e,-tail)
                    continue
                if skip==1 or e==-1 or tail==-1 or skip in (e,tail):
                    z=skip
                elif e==1 and tail==1:
                    z=1
                elif skip==-1 and (e==1 or e==tail):
                    z=tail
                elif skip==-1 and tail==1:
                    z=e
                else:
                    z=new()
                    add(-skip,z)
                    add(-e,-tail,z)
                cur[i][j]=z
                if prev2 is not None: add(-z,prev2[i][j])
        prev2,prev=prev,cur
    with Solver(name='g4',bootstrap_with=F) as solver:
        timer=Timer(seconds,solver.interrupt)
        timer.start()
        try:
            res=solver.solve_limited(expect_interrupt=True)
        finally:
            timer.cancel()
            timer.join()
        if res is not True: return res,None
        pos=set(solver.get_model())
    return True,tuple(tuple(sum(v in pos for v in row[1:]) for row in W)
                      for W in (T,U))

def certify(q,s,p,h,t,u,k):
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

start=monotonic()
for q,s,p,h in [(5,2,5,3),(7,3,7,5),(9,4,9,7)]:
    result,tu=search(q,s,p,h,4)
    assert result is True
    print("B-1 control",q,[certify(q,s,p,h,*tu,k) for k in (3,7)],flush=True)
    assert all(certify(q,s,p,h,*tu,k)[1:]==(0,q) for k in (3,7))

prior={
  16:[(14,12),(14,13)],
  17:[(13,14),(14,13),(15,12),(13,15),(14,14),(15,13),
      (14,15),(15,14),(16,13),(15,15),(16,14)],
  18:[(14,13),(13,15),(14,14),(15,13),(16,12),(13,16),
      (14,15),(15,14),(16,13),(17,12),(14,16),(15,15),(16,14),
      (17,13),(15,16),(16,15),(17,14),(16,16),(17,15),(17,16)]}
for q in range(16,23):
    s=(q+1)//2
    profiles=prior.get(q,sorted(((p,h) for p,h in product(range(1,q+1),repeat=2)
                                  if p+h>=q+s),key=lambda z:(sum(z),z)))
    failed=[]; done=0
    for p,h in profiles:
        if monotonic()-start>242: break
        res,tu=search(q,s,p,h,10 if q==16 else 5)
        done+=1
        if res is None: failed.append((p,h))
        if res is True:
            certs=[certify(q,s,p,h,*tu,k) for k in (3,4,7)]
            print("TARGET",dict(q=q,s=s,p=p,h=h,t_u=tu,
                  k3_4_7_N_redMC_longestAP=certs),flush=True)
            assert all(z[1]==0 and z[2]<=q for z in certs)
            raise SystemExit
    print("target",q,"checked",done,"of",len(profiles),"UNSAT",done-len(failed),
          "unknown",failed,flush=True)
    if done<len(profiles): break
```
