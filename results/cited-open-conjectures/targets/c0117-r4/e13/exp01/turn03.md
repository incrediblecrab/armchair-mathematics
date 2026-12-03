```python
from math import factorial
from collections import deque
from functools import lru_cache

# Certify ordinary Hall simultaneously at every width k >= max(1,b-1)
# for fixed deficit b=d-k, rather than sampling finitely many widths.
# Write lambda=(k,tau), mu=(k+1,sigma); the requested edge is
# strip(sigma) <= tau, where strip deletes sigma's first column.
B = 16

def children(t):
    for i in range(len(t)):
        if not i or t[i-1] > t[i]:
            yield t[:i] + (t[i]+1,) + t[i+1:]
    yield t + (1,)

def parents(t):
    for i, v in enumerate(t):
        if i+1 == len(t) or v > t[i+1]:
            yield t[:i] + ((v-1,) if v>1 else ()) + t[i+1:]

F = [{():1}]
for b in range(1,B+1):
    row = {}
    for t,v in F[-1].items():
        for u in children(t):
            row[u] = row.get(u,0)+v
    F.append(row)
    assert sum(v*v for v in row.values()) == factorial(b)

def mul(p,q):
    r = [0]*(len(p)+len(q)-1)
    for i,a in enumerate(p):
        for j,c in enumerate(q):
            r[i+j] += a*c
    return r

def weights(b,K):
    # Polynomial in u=k-K.  Its value is (b! f^(k,tau))^2.
    w = {}
    for t,v in F[b].items():
        p = [v]
        for i in range(1,b+1):
            p = mul(p,[K+i-(t[i-1] if i<=len(t) else 0),1])
        w[t] = mul(p,p)
    return w

def hook(t):
    n = sum(t)
    h = 1
    for i,r in enumerate(t):
        for j in range(1,r+1):
            h *= r-j+1+sum(s>=j for s in t[i+1:])
    return factorial(n)//h

def evalp(p,u):
    v=0
    for a in reversed(p):
        v=v*u+a
    return v

def strip(s):
    return tuple(x-1 for x in s if x>1)

def flowcheck(b,L,R):
    # Paths through the downward Young lattice compress the entire
    # bipartite graph. Integral max flow tests every Hall cut at once.
    total=sum(L.values())
    assert total==sum(R.values())
    parts=[t for j in range(b+1) for t in F[j]]
    ix={t:i for i,t in enumerate(parts)}
    src,snk=len(parts),len(parts)+1
    adj=[[] for _ in range(snk+1)]
    def edge(i,j,c):
        if c:
            a=[j,len(adj[j]),c]
            z=[i,len(adj[i]),0]
            adj[i].append(a)
            adj[j].append(z)
    for t,w in L.items():
        edge(src,ix[t],w)
    for s,w in R.items():
        edge(ix[strip(s)],snk,w)
    for t in parts:
        for p in parents(t):
            edge(ix[t],ix[p],total+1)
    out=0
    while out<total:
        lev=[-1]*len(adj)
        lev[src]=0
        q=deque([src])
        while q:
            i=q.popleft()
            if lev[snk]>=0 and lev[i]>=lev[snk]:
                break
            for j,_,v in adj[i]:
                if v and lev[j]<0:
                    lev[j]=lev[i]+1
                    q.append(j)
        if lev[snk]<0:
            A=[t for t,w in L.items() if w and lev[ix[t]]>=0]
            C=[s for s,w in R.items() if w and lev[ix[strip(s)]]>=0]
            return sum(L[t] for t in A)-sum(R[s] for s in C),A,C
        it=[0]*len(adj)
        def send(i,v):
            if i==snk:
                return v
            while it[i]<len(adj[i]):
                e=adj[i][it[i]]
                if e[2] and lev[e[0]]==lev[i]+1:
                    a=send(e[0],min(v,e[2]))
                    if a:
                        e[2]-=a
                        adj[e[0]][e[1]][2]+=a
                        return a
                it[i]+=1
            return 0
        while out<total:
            z=send(src,total-out)
            if not z:
                break
            out+=z
    return None

certs=finite=0
for b in range(1,B+1):
    K=max(1,b-1)
    L,R=weights(b,K),weights(b-1,K+1)
    for a,w,c in ((b,L,K),(b-1,R,K+1)):
        for t,p in w.items():
            assert min(p)>=0
            for u in (0,3):
                v=hook((c+u,)+t) if not t or t[0]<=c+u else 0
                assert evalp(p,u)==(factorial(a)*v)**2
    H=list(map(sum,zip(*L.values())))
    J=list(map(sum,zip(*R.values())))
    LJ={t:mul(p,J) for t,p in L.items()}
    RH={s:mul(p,H) for s,p in R.items()}
    for j in range(4*b-1):
        err=flowcheck(b,{t:p[j] for t,p in LJ.items()},
                        {s:p[j] for s,p in RH.items()})
        if err:
            print("coefficient-flow obstruction only:",b,K,j,err,flush=True)
            raise SystemExit
        certs+=1
    for k in range(1,K):
        A={t:hook((k,)+t)**2 for t in F[b] if not t or t[0]<=k}
        C={s:hook((k+1,)+s)**2 for s in F[b-1] if not s or s[0]<=k+1}
        h,j=sum(A.values()),sum(C.values())
        err=flowcheck(b,{t:w*j for t,w in A.items()},
                        {s:w*h for s,w in C.items()})
        if err:
            print("actual ordinary Hall failure:",k+b,k,err,flush=True)
            raise SystemExit
        finite+=1
    print("all widths certified at deficit",b,
          "cumulative coefficient flows",certs,"finite exceptions passed",finite,
          flush=True)
```
