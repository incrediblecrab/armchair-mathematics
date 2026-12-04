```python
from itertools import combinations
from functools import lru_cache
from collections import Counter
from time import monotonic
from pysat.solvers import Minisat22

n, m, a, b = 20, 7, 7, 5
N = n+m
rows = [[16,31,16,31,31],[30,30,24,26,0],[31,13,13,13,13]]
B = [[False]*n for _ in range(n)]
for u,v in combinations(range(n),2):
    i,x = divmod(u,5)
    j,y = divmod(v,5)
    if i == j:
        z = False
    elif j == i+1:
        z = bool(rows[i][x] >> y & 1)
    elif (i,j) == (0,3):
        reachable = 1 << x
        for M in rows:
            new = 0
            for k in range(5):
                if reachable >> k & 1:
                    new |= M[k]
            reachable = new
        z = not (reachable >> y & 1)
    else:
        z = True
    B[u][v] = B[v][u] = z

def red_formula(E, top):
    size = len(E)
    L = R = {(i,j):True for i in range(size) for j in range(i,size)}
    clauses = []
    for k in range(2,a+1):
        l,r = {},{}
        for w in range(k-1,size):
            for i in range(size-w):
                j=i+w
                x=E[i][j]
                red=not x if type(x) is bool else -x
                for target,old,inner in ((l,l.get((i,j-1),False),R[i+1,j]),
                                         (r,r.get((i+1,j),False),L[i,j-1])):
                    if old is True or (inner is True and red is True):
                        val=True
                    elif red is False or inner is False:
                        val=old
                    else:
                        term=[z for z in (red,inner) if z is not True]
                        if k==a:
                            clauses.append([-z for z in term])
                            val=old
                        elif old is False and len(term)==1:
                            val=term[0]
                        else:
                            top+=1
                            val=top
                            clauses.append([-z for z in term]+[val])
                            if old is not False:
                                clauses.append([-old,val])
                    if k==a and val is True:
                        return None
                    target[i,j]=val
        L,R=l,r
    return clauses

def certificate(E):
    @lru_cache(None)
    def f(i,j,k):
        if E[i][j]:
            return 0
        if k==2:
            return 1
        return sum(f(j,t,k-1) for t in range(min(i,j)+1,max(i,j)))
    I=sum(f(i,j,a) for i,j in combinations(range(N),2))
    R=sum(f(j,i,a) for i,j in combinations(range(N),2))
    C=sum(all(E[S[k-1]][S[k]] for k in range(b))
          for S in combinations(range(N),b))
    return I,R,C

def incidence(gap):
    p=[(gap+i)%n for i in range(n)]
    E=[[False]*N for _ in range(N)]
    v=0
    for i,j in combinations(range(N),2):
        if j<n:
            x=B[p[i]][p[j]]
        else:
            v+=1
            x=v
        E[i][j]=E[j][i]=x
    # In the circular order p followed by the new interval, each mixed
    # perimeter consists of an old path, a new path and two crossing edges.
    blue=[]
    for h in range(1,b):
        endpoints={(s[0],s[-1]) for s in combinations(range(n),h)
                   if all(E[u][w] for u,w in zip(s,s[1:]))}
        for t in combinations(range(n,N),b-h):
            inside=[-E[u][w] for u,w in zip(t,t[1:])]
            for u,w in endpoints:
                blue.append(inside+[-E[w][t[0]],-E[u][t[-1]]])
    for t in combinations(range(n,N),b):
        blue.append([-E[t[k-1]][t[k]] for k in range(b)])
    assert not any(all(E[t[k-1]][t[k]] for k in range(b))
                   for t in combinations(range(n),b))
    # One role variable per new vertex; an increasing blue edge forces
    # its earlier endpoint to be a source and its later endpoint a sink.
    extra=[[E[n][N-1]]]
    for i,j in combinations(range(n,N),2):
        extra.extend(([-E[i][j],v+1+i-n],[-E[i][j],-(v+1+j-n)]))
    return p,E,v+m,blue,extra

def main():
    start=monotonic()
    jobs=[]
    fixed=0
    for gap in range(n):
        p,E,top,blue,extra=incidence(gap)
        for cut in range(N):
            t=list(range(cut,N))+list(range(cut))
            F=[[E[u][v] for v in t] for u in t]
            red=red_formula(F,top)
            if red is None:
                fixed+=1
            else:
                jobs.append((gap,cut,p,t,F,red,blue,extra))
    print("20 insertion gaps x 27 final cuts; fixed red obstructions",fixed,
          "solver layouts",len(jobs),flush=True)
    # First try the specified interval family, then drop BOTH restrictions.
    # A reversed 20-tile is covered by reflecting the entire linear order.
    for restricted,sec,budget in [(True,105,15000),(False,264,35000)]:
        cnt=Counter()
        residual=[]
        for gap,cut,p,t,F,red,blue,extra in jobs:
            if monotonic()-start>sec:
                break
            with Minisat22(bootstrap_with=blue+red+(extra if restricted else [])) as s:
                s.conf_budget(budget)
                ok=s.solve_limited()
                if ok is True:
                    pos=set(s.get_model())
                    M=[[(v if type(v) is bool else v in pos) for v in row] for row in F]
                    cert=certificate(M)
                    assert cert==(0,0,0)
                    print("WITNESS (7,5,27), gap and cut",gap,cut,
                          "restricted",restricted,"blue row masks in final order",
                          [sum(1<<j for j,z in enumerate(row) if z) for row in M],
                          "certificate",cert,flush=True)
                    return
                key="unsat" if ok is False else "budget"
                cnt[key]+=1
                if ok is None:
                    residual.append((gap,cut))
        print("restricted" if restricted else "fully free new edges",
              dict(cnt),"unattempted",len(jobs)-sum(cnt.values()),
              "first unresolved",residual[:8],flush=True)

main()
```
