```python
from itertools import product
from threading import Timer
from time import monotonic
from pysat.solvers import Solver

def solve(q, s, p, h, seconds):
    # Maximal caps suffice: if all t_i >= 1, absorb the first middle
    # vertex. Old t_i decrease by one; the new row has t=q-1.
    # Its far-cap edges are red by the middle-endpoint cycle test.
    # At p=q, all t_i >= 1 would already give a blue (q+1)-clique.
    if min(p,h) == 0 or p+h < q+s:
        return False, None
    F, top = [[1]], 1
    def var():
        nonlocal top
        top += 1
        return top
    def clause(*xs):
        if 1 not in xs:
            F.append([x for x in xs if x != -1])
    def AND(a,b):
        if a == -1 or b == -1 or a == -b: return -1
        if a == 1 or a == b: return b
        if b == 1: return a
        z = var()
        F.extend(([-z,a],[-z,b],[z,-a,-b]))
        return z
    def OR(a,b):
        return -AND(-a,-b)
    def rows(m):
        A = [[1]+[var() for _ in range(q-1)]+[-1] for _ in range(m)]
        for row in A:
            for j in range(1,q-1):
                clause(-row[j+1],row[j])
        clause(*(-row[1] for row in A))
        return A
    T,U = rows(p), rows(h)
    def ge(row,j):
        return 1 if j<=0 else -1 if j>=q else row[j]
    def counts(A):
        m = len(A)
        # Z[j][a] means at least a entries of the array are >= j.
        Z = [[1]*(m+1)]
        for j in range(1,q+1):
            v = [row[j] for row in A]
            # Batcher odd-even sorting network, descending, padded by false.
            size = 1 << (m-1).bit_length()
            v += [-1]*(size-m)
            def merge(i,n,r):
                if 2*r < n:
                    merge(i,n,2*r)
                    merge(i+r,n,2*r)
                    inds = range(i+r,i+n-r,2*r)
                else:
                    inds = (i,)
                for a in inds:
                    x,y = v[a],v[a+r]
                    v[a],v[a+r] = OR(x,y),AND(x,y)
            def sort(i,n):
                if n>1:
                    sort(i,n//2)
                    sort(i+n//2,n//2)
                    merge(i,n,1)
            sort(0,size)
            z = [1]+v[:m]
            Z.append(z)
            for a in range(1,m+1):
                clause(-z[a],Z[j-1][a])
                if a+j > q: clause(-z[a])  # local blue clique
                if a <= s+1-j: clause(z[a])  # blue degree of j-th middle vertex
        return Z
    S,V = counts(T),counts(U)
    def at_least(Z,j,a):
        if a<=0: return 1
        if a>=len(Z[0]): return -1
        if j<=0: return 1
        if j>=q: return -1
        return Z[j][a]
    M = 2*q+s-p-h-1
    # Low rows and low columns together form a blue clique.
    for x in range(q):
        for a in range(1,p+1):
            b = q+1-a
            if 1<=b<=h:
                clause(at_least(S,x+1,p-a+1),at_least(V,M-x+1,h-b+1))

    n = p+2*q+h
    E = [[-1]*n for _ in range(n)]
    for i in range(n):
        for j in range(i+1,n):
            if j<p or i>=n-h:
                e = 1
            elif i<p and j>=n-h:
                e = var()
                A,B = T[i],U[n-1-j]
                for x in range(q):
                    clause(e,ge(A,x+1),ge(B,M-x+1))
                    clause(-e,-ge(A,x),-ge(B,M+1-x))
            elif i<p:
                e = ge(T[i],j-p+1)
            elif j>=n-h:
                e = ge(U[n-1-j],n-h-i)
            else:
                e = 1 if (i<p+q)==(j<p+q) else -1
            E[i][j] = e

    def state(skip,e,t):
        if skip==1 or e==-1 or t==-1: return skip
        if e==1 and t==1: return 1
        if skip==e or skip==t: return skip
        if skip==-1:
            if e==1 or e==t: return t
            if t==1: return e
        z = var()
        clause(-skip,z)
        clause(-e,-t,z)
        return z
    prev = [[1]*n for _ in range(n)]
    for m in range(2,q+2):
        left = (q+1-m)%2==0
        cur = [[-1]*n for _ in range(n)]
        for w in range(m,n+1):
            for i in range(n-w+1):
                j=i+w-1
                skip,tail = ((cur[i][j-1],prev[i+1][j]) if left
                             else (cur[i+1][j],prev[i][j-1]))
                cur[i][j]=state(skip,E[i][j],tail)
        prev=cur
    for row in prev: clause(-row[-1])
    with Solver(name='g4',bootstrap_with=F) as solver:
        timer=Timer(seconds,solver.interrupt)
        timer.start()
        try:
            ans=solver.solve_limited(expect_interrupt=True)
        finally:
            timer.cancel()
            timer.join()
        if ans is not True: return ans,None
        pos=set(solver.get_model())
    return True,tuple(tuple(sum(v in pos for v in a[1:q]) for a in rows)
                      for rows in (T,U))

def certificate(q,s,p,h,t,u,k=7):
    n=(k-1)*q+s
    def edge(i,j):
        if j<p or i>=n-h: return True
        if i<p and j>=n-h: return t[i]+u[n-1-j]<=2*q+s-p-h-1
        if i<p: return j-p<t[i]
        if j>=n-h: return n-h-i<=u[n-1-j]
        return j-i<q
    B=[[i<j and edge(i,j) for j in range(n)] for i in range(n)]
    pred=[[i for i in range(j) if not B[i][j]] for j in range(n)]
    red=0
    for a in range(n-k+1):
        ways=[int(i==a) for i in range(n)]
        for _ in range(k-1):
            ways=[sum(ways[i] for i in col) for col in pred]
        red+=sum(ways[j] for j in range(a+k-1,n) if not B[a][j])
    prev=[[1]*n for _ in range(n)]
    for m in range(2,q+2):
        left=(q+1-m)%2==0
        cur=[[0]*n for _ in range(n)]
        for w in range(m,n+1):
            for i in range(n-w+1):
                j=i+w-1
                cur[i][j]=(cur[i][j-1]+B[i][j]*prev[i+1][j] if left
                           else cur[i+1][j]+B[i][j]*prev[i][j-1])
        prev=cur
    return n,red,sum(row[-1] for row in prev)

start=monotonic()
prior={14:[(12,11)],15:[(13,12)],
       16:[(12,12),(12,13),(13,12),(14,11),(13,13),
           (14,12),(14,13),(15,12),(15,13)]}
for q in range(14,26):
    s=(q+1)//2
    profiles=prior.get(q,sorted(((p,h) for p,h in product(range(1,q+1),repeat=2)
                                  if p+h>=q+s),key=lambda z:(sum(z),z)))
    bad=[]; done=0
    for p,h in profiles:
        if monotonic()-start>240: break
        res,model=solve(q,s,p,h,12 if q in prior else 3)
        done+=1
        if res is None: bad.append((p,h))
        if res is True:
            t,u=model
            cert=certificate(q,s,p,h,t,u)
            print("TARGET MODEL",dict(q=q,s=s,p=p,h=h,
                  c=[v+p+1-q for v in t],d=[v+h+1-q for v in u],
                  N_redMC_blueAP=cert),flush=True)
            assert cert[1:]==(0,0)
            raise SystemExit
    print("q",q,"canonical profiles checked",done,"of",len(profiles),
          "UNSAT",done-len(bad),"unknown",bad,flush=True)
    if done<len(profiles): break
```
