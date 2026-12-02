```python
from itertools import product
from threading import Timer
from time import monotonic
from collections import Counter
from pysat.solvers import Glucose4

start = monotonic()
deadline = start + 263
stats = Counter()
seen = {}

def audit(n,p,b,D):
    def blue(x,y):
        return y-x in D[x%p][y%p]
    lo,hi = [1]*n,[1]*n
    adj = [[] for _ in range(n)]
    for w in range(1,n):
        for x in range(n-w):
            y=x+w
            if blue(x,y):
                adj[x].append(y)
            else:
                u,v=hi[y]+1,lo[x]+1
                lo[x],hi[y]=max(lo[x],u),max(hi[y],v)
    cycles=0
    for x in range(n):
        ways=[0]*n
        ways[x]=1
        for _ in range(b-1):
            nxt=[0]*n
            for i,z in enumerate(ways):
                if z:
                    for j in adj[i]:
                        nxt[j]+=z
            ways=nxt
        cycles+=sum(ways[j] for j in adj[x])
    inter=None
    if b==3:
        inter=sum(len({u+v for u in D[r][s] for v in D[s][t] if r+u+v<n}
                      & D[r][t]) for r,s,t in product(range(p),repeat=3))
    return max(lo),max(hi),cycles,inter

def search(n,p,b,cap,budget):
    with Glucose4() as S:
        nv=0
        def var():
            nonlocal nv
            nv+=1
            return nv
        edges={(r,w):var() for r in range(p) for w in range(1,n-r)}
        # Reachability of exactly k increasing blue edges. Split at
        # edge floor(k/2). At the root prohibit the blue closing edge.
        levels={1:edges}
        def level(k):
            if k in levels:
                return levels[k]
            i=k//2
            j=k-i
            left,right=level(i),level(j)
            dest={}
            for (r,w),e in edges.items():
                if w<k:
                    continue
                z=-e if k==b-1 else var()
                dest[r,w]=z
                for u in range(i,w-j+1):
                    S.add_clause([-left[r,u],-right[(r+u)%p,w-u],z])
            levels[k]=dest
            return dest
        level(b-1)
        low,high=[[] for _ in range(p)],[[] for _ in range(p)]
        def grow(old,other,e):
            cur=[var() for _ in range(min(cap-1,max(len(old),len(other)+1)))]
            S.add_clause([e,cur[0]])
            for t,z in enumerate(old):
                S.add_clause([-z,cur[t]])
            for t,z in enumerate(other):
                S.add_clause([e,-z]+([cur[t+1]] if t+1<len(cur) else []))
            for u,v in zip(cur,cur[1:]):
                S.add_clause([u,-v])
            return cur
        for w in range(1,n):
            for r in range(min(p,n-w)):
                s=(r+w)%p
                x,y=low[r],high[s]
                low[r],high[s]=grow(x,y,edges[r,w]),grow(y,x,edges[r,w])
        timer=Timer(max(.02,min(budget,deadline-monotonic())),S.interrupt)
        timer.start()
        try:
            ok=S.solve_limited(expect_interrupt=True)
        finally:
            timer.cancel()
            timer.join()
        if ok is not True:
            return ("UNSAT" if ok is False else "open"),None,None
        yes={z for z in S.get_model() if z>0}
        D=[[set() for _ in range(p)] for _ in range(p)]
        for (r,w),e in edges.items():
            if e in yes:
                D[r][(r+w)%p].add(w)
        cert=audit(n,p,b,D)
        assert max(cert[:2])<=cap and cert[2]==0 and cert[3] in (0,None)
        return "SAT",[[sorted(ds) for ds in row] for row in D],cert

def test(a,b,p,delta=0,cap=None,budget=2):
    if cap is None:
        cap=a-1
    n=(a-1)*(2*b-1)//2+delta
    key=(n,p,b,cap)
    if key in seen:
        return seen[key]
    if monotonic()>deadline:
        return "skipped",None,None
    ans=search(n,p,b,cap,budget)
    seen[key]=ans
    status,D,cert=ans
    stats[b,delta,cap-a,status]+=1
    if status=="SAT" and cap<a and delta==0:
        print("COUNTEREXAMPLE a,b,N,p",a,b,n,p,"D",D,
              "audit (low max,high max,blue cycles,triangle intersection total)",cert,
              flush=True)
        raise SystemExit
    return ans

# Exact optima, not just rejection at the target, for free period five.
for a in range(7,15):
    n=5*(a-1)//2
    lower=a-1
    attempts=[]
    for cap in range(a-1,a+5):
        st,D,cert=test(a,3,5,cap=cap,budget=2.8)
        attempts.append((cap,st))
        if st=="UNSAT":
            lower=cap+1
        if st=="SAT":
            print("free p=5 b=3 a,N",a,n,"optimum in",[lower,max(cert[:2])],
                  "audit",cert,"attempts",attempts,flush=True)
            if a==9:
                print("a=9 attaining D",D,flush=True)
            break
    else:
        print("a,N",a,n,"attempts",attempts,flush=True)

# Free periodic windows for b>3. Test p=5 and periods adapting to a.
pairs=[(4,9),(5,7),(6,6),(7,4),(8,4),(9,4),(10,4),
       (6,7),(7,5),(8,5),(9,5),(5,9),(4,13),(6,9),(7,7),
       (5,12),(4,17),(5,15),(4,21)]
for a,b in pairs:
    line=[]
    for p in dict.fromkeys((5,a-1,2*(a-1))):
        st,_,_=test(a,b,p,budget=1.35)
        line.append((p,st))
    print("a,b,N",a,b,(a-1)*(2*b-1)//2,"(period,status)",line,flush=True)

# Push the translation period toward half the host order in the first
# unresolved triangle cases. Check N-1 as a boundary control.
printed=False
for a in (9,10,11,12,13,14,16,18):
    n=5*(a-1)//2
    line=[]
    for p in dict.fromkeys((a-1,a,n//2,n//2+1,(n+2)//3)):
        for delta in (0,-1):
            st,D,cert=test(a,3,p,delta,budget=1.3 if delta==0 else .7)
            line.append((p,delta,st))
            if st=="SAT" and not printed:
                print("boundary control a,b,N_actual,p",a,3,n+delta,p,
                      "D",D,"audit",cert,flush=True)
                printed=True
    print("triangle a,N",a,n,"(period,delta,status)",line,flush=True)
    if monotonic()>deadline:
        break
print("distinct completed instances",len(seen),"elapsed",round(monotonic()-start,1),
      "counts (b,delta,cap-a,status)",dict(sorted(stats.items())),flush=True)
```
