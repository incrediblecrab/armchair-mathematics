```python
from math import comb
from itertools import combinations
from functools import lru_cache
from threading import Timer
from pysat.solvers import Solver
from time import monotonic

def C(n,k):
    return comb(n,k) if 0 <= k <= n else 0

@lru_cache(None)
def rows(m):
    return [[int(t==k) for t in range(6)] if k<=5 else
            [(-1)**(5-t)*C(m-t,k-t)*C(k-t-1,5-t) for t in range(6)]
            for k in range(m+1)]

# Recover counts on an m-face from layers 0..3 and its two top layers.
def extend(m,lo,top,nexttop,n):
    W=rows(m)
    a,b=W[m][4:]; c,d=W[m-1][4:]; det=a*d-b*c
    r=top-sum(x*y for x,y in zip(lo,W[m]))
    s=nexttop-sum(x*y for x,y in zip(lo,W[m-1]))
    A=r*d-b*s; B=a*s-r*c
    if A%det or B%det: return
    u=lo+[A//det,B//det]
    z=u+[sum(x*y for x,y in zip(u,w)) for w in W[6:]]
    if all(0<=v<=C(m,k) for k,v in enumerate(z)):
        return z+[0]*(n-m)

def types(n,H):
    D=[]
    for a in range(2):
        for b in range(min(n-1,H[2])+1):
            for c in range(min(C(n-1,2),H[3])+1):
                u=[H[0],H[1]-a,H[2]-b,H[3]-c]
                q=extend(n-1,u,1-a,n-1-b,n)
                if q is None: continue
                v=tuple(h-w for h,w in zip(H,q))
                if all(v[k]==C(n-1,k-1)-q[n-k] for k in range(n+1)):
                    D.append(v)
    return D

def pairs(n,H,d,e):
    # J[k] counts negative k-sets containing both coordinates.
    # R[k] counts negative k-sets avoiding both.
    m=n-2
    for b in range(2):
        for c in range(min(m,d[3],e[3])+1):
            lo=[H[k]-d[k]-e[k]+j for k,j in enumerate((0,0,b,c))]
            R=extend(m,lo,1-b,m-c,n)
            if R is None: continue
            J=[r-h+x+y for r,h,x,y in zip(R,H,d,e)]
            if all(J[k]==C(m,k-2)-R[n-k] and
                   0<=d[k]-J[k]<=C(m,k-1) and 0<=e[k]-J[k]<=C(m,k-1)
                   for k in range(n+1)):
                yield tuple(J[2:6])

def reach(groups,goal,i,j):
    X,Y=goal[i],goal[j]
    mask=(1<<(Y+1))-1
    dp=[1]+[0]*X
    for count,V in groups:
        shifts={(v[i],v[j]) for v in V if v[i]<=X and v[j]<=Y}
        for _ in range(count):
            nxt=[0]*(X+1)
            for x,bits in enumerate(dp):
                if bits:
                    for a,b in shifts:
                        if x+a<=X: nxt[x+a]|=(bits<<b)&mask
            dp=nxt
            if not any(dp): return False
    return bool((dp[X]>>Y)&1)

def filter_types(n,H,D,M):
    active=set(range(len(D)))
    while True:
        keep=set()
        for t in active:
            d=D[t]
            groups=[]
            for g,count in ((1,H[1]),(0,n-H[1])):
                count-=int(d[1]==g)
                if not count: continue
                V={p+(D[u][2],D[u][3]) for u in active if D[u][1]==g
                   for p in M[t,u]}
                if not V: break
                groups.append((count,V))
            else:
                goal=[(k-1)*d[k] for k in range(2,6)]+[2*H[2]-d[2],3*H[3]-d[3]]
                if not all(sum(h*min(v[i] for v in V) for h,V in groups)<=x<=
                           sum(h*max(v[i] for v in V) for h,V in groups)
                           for i,x in enumerate(goal)): continue
                if all(reach(groups,goal,i,j) for i,j in
                       [(0,1),(0,2),(1,2),(0,4),(1,5),(0,5),(1,4),(4,5),(2,3)]):
                    keep.add(t)
        if keep==active: return sorted(keep)
        active=keep

# If pair-incidence arithmetic alone leaves types, enforce actual negative
# sets at layers 2,3,4, sharing the same variables across all coordinates.
def sat_test(n,H,D,M,T,seconds):
    with Solver(name='g4') as S:
        nv=0
        def var():
            nonlocal nv
            nv+=1
            return nv
        add=S.add_clause
        def total(xs,cap):
            if len(xs)==1: return xs
            h=len(xs)//2
            A=total(xs[:h],cap); B=total(xs[h:],cap)
            O=[var() for _ in range(min(cap,len(A)+len(B)))]
            for a in range(len(A)+1):
                for b in range(min(len(B),len(O)-a)+1):
                    k=a+b
                    if k:
                        add(([-A[a-1]] if a else [])+([-B[b-1]] if b else [])+[O[k-1]])
                    if k<len(O):
                        add(([A[a]] if a<len(A) else [])+([B[b]] if b<len(B) else [])+[-O[k]])
            return O
        def exact_if(v,A,k):
            if k: add([-v,A[k-1]])
            if k<len(A): add([-v,-A[k]])
        X=[{t:var() for t in T if D[t][1]==int(i<H[1])} for i in range(n)]
        for i,V in enumerate(X):
            add(list(V.values()))
            for a,b in combinations(V.values(),2): add([-a,-b])
            if i and V.keys()==X[i-1].keys():
                for t in V:
                    for u in X[i-1]:
                        if u>t: add([-V[t],-X[i-1][u]])
        Z={s:var() for k in (2,3,4) for s in combinations(range(n),k)}
        for i,V in enumerate(X):
            for k in (2,3,4):
                A=total([v for s,v in Z.items() if len(s)==k and i in s],
                        1+max(D[t][k] for t in V))
                for t,v in V.items(): exact_if(v,A,D[t][k])
        for i,j in combinations(range(n),2):
            options={(t,u):{p[:3] for p in M[t,u]} for t in X[i] for u in X[j]}
            sig={p:var() for E in options.values() for p in E}
            for (t,u),E in options.items():
                add([-X[i][t],-X[j][u]]+[sig[p] for p in E])
            if not sig: continue
            for k in (3,4):
                A=total([v for s,v in Z.items() if len(s)==k and i in s and j in s],
                        1+max(p[k-2] for p in sig))
                for p,v in sig.items(): exact_if(v,A,p[k-2])
            for p,v in sig.items(): add([-v,Z[i,j] if p[0] else -Z[i,j]])
        timer=Timer(seconds,S.interrupt)
        timer.start()
        try: return S.solve_limited(expect_interrupt=True)
        finally: timer.cancel(); timer.join()

cases=[(13,(0,4,17,17,5,149,610)),
       (14,(0,3,15,22,20,181,795,1716)),(14,(0,4,21,34,22,154,759,1716)),
       (14,(0,5,27,46,24,127,723,1716)),(14,(0,6,33,58,26,100,687,1716)),
       (14,(0,7,39,70,28,73,651,1716)),(14,(0,8,45,82,30,46,615,1716)),
       (14,(1,11,40,54,9,93,696,1716))]
start=monotonic()
for n,h in cases:
    H=list(h)+[C(n,k)-h[n-k] for k in range(len(h),n+1)]
    D=types(n,H)
    M={(t,u):list(pairs(n,H,d,e)) for t,d in enumerate(D) for u,e in enumerate(D)}
    T=filter_types(n,H,D,M)
    possible=all(any(D[t][1]==g for t in T) for g in (0,1))
    print(n,h[:3],"coordinate types before/after pair filter",len(D),len(T),
          "both singleton colors possible:",possible,flush=True)
    if possible and monotonic()-start<250:
        print("  shared-set SAT (False excludes profile):",
              sat_test(n,H,D,M,T,20),flush=True)
```
