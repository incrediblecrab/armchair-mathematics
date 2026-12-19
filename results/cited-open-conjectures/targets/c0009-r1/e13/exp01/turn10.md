```python
from functools import lru_cache
from itertools import accumulate, combinations
from collections import Counter
import time
import numpy as np
from pysat.solvers import Solver

# Exact label instances. Process potential red cross-edges from longest
# to shortest. A prefix ending at a lower (upper) vertex can be extended
# by the current edge to its upper (lower) vertex. Once an edge stays
# in one clique, the rest of the nested path must stay in that clique.
# Thus every prefix has an immediate, position-dependent height ceiling.
def profiles(b):
    def rec(n,t):
        if n==1:
            yield (t,)
            return
        for x in range(t+1):
            for d in rec(n-1,t-x):
                yield (x,)+d
    for z in rec(b,4):
        d=(1+z[0],)+z[1:-1]+(1+z[-1],)
        if d<=d[::-1]:
            yield d

def key(d):
    p=d[0],d[1],sum(d[2:-2]),d[-2],d[-1]
    return min(p,p[::-1])

base={(1,0,4,0,1),(1,0,2,0,3),(1,0,1,0,4),(1,0,1,1,3),
      (1,0,1,3,1),(1,0,0,0,5),(1,0,0,1,4),(1,0,0,2,3),
      (1,0,0,3,2),(1,0,0,4,1),(1,1,0,0,4),(2,0,0,0,4),
      (1,0,2,2,1),(1,0,3,0,2),(1,0,3,1,1)}

def instance(k,d):
    w=[k-x for x in d]; b=len(w); q=min(range(1,b-1),key=w.__getitem__)
    cut=[0]+list(accumulate(w)); n=cut[-1]
    G=[list(range(cut[i],cut[i+1])) for i in range(b)]
    group=[i for i in range(b) for _ in G[i]]
    top=1; cl=[[1]]
    def var():
        nonlocal top
        top+=1
        return top
    def add(*c):
        if 1 not in c: cl.append([x for x in c if x!=-1])
    bits=[[((1 if j==v-cut[q] else -1) if group[v]==q else var())
           for j in range(w[q])] for v in range(n)]
    E={}
    for i in sorted((i for i in range(b) if i!=q),key=lambda i:abs(i-q)):
        # Make the auxiliary blue edges encode true reach sets. For
        # any avoiding coloring these exact reach sets exist. Saturating
        # it afterwards by the specified mask rules only adds blue.
        near=i+(1 if i<q else -1)
        for v in G[i]:
            if near==q:
                for j,u in enumerate(G[q]):
                    E[min(v,u),max(v,u)]=bits[v][j]
                continue
            edges=[]
            for u in G[near]:
                e=var()
                E[min(u,v),max(u,v)]=e
                edges.append(e)
            for h in range(w[q]):
                witnesses=[]
                for u,e in zip(G[near],edges):
                    x=bits[u][h]
                    add(-e,-x,bits[v][h])
                    t=var(); witnesses.append(t)
                    add(-t,e);add(-t,x)
                add(-bits[v][h],*witnesses)
    for u in G[0]:
        for v in G[-1]:
            e=E[u,v]=var()
            for x,y in zip(bits[u],bits[v]):
                add(-e,-x,-y)

    # A threshold denotes an attained prefix length in crossing EDGES.
    # Only forward implications are needed for prohibiting long paths.
    low=[[1] for _ in range(n)]; high=[[1] for _ in range(n)]
    def step(old,source,e,cap):
        mx=min(cap,max(len(old)-1,len(source)))
        out=[1]
        for s in range(1,mx+1):
            old_s=old[s] if s<len(old) else -1
            if s-1>=len(source):
                out.append(old_s);continue
            inc=source[s-1]
            if old_s==-1 and inc==1:out.append(-e);continue
            t=var()
            add(-old_s,t);add(-inc,e,t)
            if s>1:add(-t,out[-1])
            out.append(t)
        if cap<len(source):add(-source[cap],e)
        return out
    for (x,y),e in sorted(E.items(),key=lambda z:z[0][0]-z[0][1]):
        i,j=group[x],group[y]
        L,H=low[x],high[y]
        low[x]=step(L,H,e,k-1-(cut[i+1]-1-x))
        high[y]=step(H,L,e,k-1-(y-cut[j]))

    # Explicit short clauses also propagate paths that switch from
    # closing edges to a terminal interface.
    short=set()
    def dfs(v,lo,hi,right,ed):
        need=k-len(ed)
        if hi-lo+1<need:return
        g=group[v]
        if min(hi,cut[g+1]-1)-max(lo,cut[g])+1>=need:
            short.add(tuple(sorted(ed)))
            return
        if len(ed)>=4:return
        for u in range(lo,hi+1):
            e=E.get((min(v,u),max(v,u)))
            if e is None:continue
            a,z=(lo,u-1) if right else (u+1,hi)
            if z-a+1>=need-1:dfs(u,a,z,not right,ed+(e,))
    for v in range(n):
        dfs(v,v+1,n-1,True,())
        dfs(v,0,v-1,False,())
    cl.extend(short)
    return cl,bits,w,q

def certify(k,w,q,M):
    grp=[i for i in range(len(w)) for _ in range(w[i])]
    n=len(M); b=len(w)
    B=np.zeros((n,n),dtype=object)
    for i,j in combinations(range(n),2):
        u,v=grp[i],grp[j]; x,y=M[i],M[j]
        if u==v:z=False
        elif (u,v)==(0,b-1):z=not(x&y)
        elif v!=u+1:z=True
        elif v<=q:z=not(y&~x)
        else:z=not(x&~y)
        B[i,j]=int(z)
    D={(i,j):1-B[i,j] for i,j in combinations(range(n),2)}
    F=D.copy()
    for _ in range(3,k+2):
        D,F=({(i,j):(1-B[i,j])*sum(F[t,j] for t in range(i+1,j)) for i,j in D},
             {(i,j):(1-B[i,j])*sum(D[i,t] for t in range(i+1,j)) for i,j in F})
    P=np.linalg.matrix_power(B,b-1)
    return sum(D.values()),sum(F.values()),int(np.sum(B*P)),int(np.sum(P))

start=time.monotonic()
for b,k in ((5,11),(5,12),(6,11),(6,12),(7,11),(7,12)):
    old=base|({(3,0,0,0,3)} if k==11 else set())
    todo=[d for d in profiles(b) if key(d) not in old]
    todo.sort(key=lambda d:(-max(d[1:-1]),sum(x!=0 for x in d),d))
    excluded=[];unknown=0
    phase=time.monotonic()
    for d in todo:
        cl,bits,w,q=instance(k,d)
        with Solver(name='cadical195',bootstrap_with=cl) as s:
            s.conf_budget(30000 if b==5 else 11000)
            res=s.solve_limited()
            if res:
                m={v for v in s.get_model() if v>0}
                M=[sum(1<<j for j,t in enumerate(row) if t in m) for row in bits]
                counts=certify(k,w,q,M)
                print("HIT a,b",k+1,b,"widths",w,"Q",q,"ordered masks",
                      [M[sum(w[:i]):sum(w[:i+1])] for i in range(b)],
                      "direct/reflected/blue cycles/blue paths",counts,flush=True)
                assert counts[:3]==(0,0,0)
                raise SystemExit
        if res is False:excluded.append(d)
        else:unknown+=1
        if time.monotonic()-phase>(54 if b==5 else 34):break
    print("exact masks",k,b,"newly excluded in this batch",excluded,
          "unknown",unknown,"untried",len(todo)-len(excluded)-unknown,
          "elapsed",round(time.monotonic()-start,1),flush=True)
```
