```python
from functools import lru_cache
from itertools import accumulate, combinations
from collections import Counter
import time, threading
import numpy as np
from pysat.solvers import Solver

@lru_cache(None)
def words(k,w):
    out=[]
    for m in range(1,1<<w):
        I=tuple(i for i in range(w) if m>>i&1)
        g=len(I)
        for t,i in enumerate(I,1):
            if 2*t+w-i-1>k:
                g=max(g,k+1-t)
                break
        out.append((I,g))
    G={():-1,**{}}
    G.update(out)
    return [(I,len(I),g,max(G[I[:j]+I[j+1:]] for j in range(len(I))))
            for I,g in out]

@lru_cache(None)
def rectangles(k,u,v,slack,adjacent,cap):
    # For no blue link from X to Y across >=2 interfaces, expanding
    # from both ends of the interval gives gain(X)+gain(Y)<=k+slack.
    # Across one interface, use only gain(X)+|Y| and |X|+gain(Y).
    pairs=set()
    for mode in ([0,1] if adjacent else [2]):
        groups={}
        for J,s,g,h in words(k,v):
            val,prev=(s,s-1) if mode==0 else (g,h)
            groups.setdefault((s,val,prev),[]).append(J)
        for I,s,g,h in words(k,u):
            val,prev=(s,s-1) if mode==1 else (g,h)
            for (t,other,pother),JJ in groups.items():
                if s*t>cap or val+other<=k+slack: continue
                if prev+other>k+slack or val+pother>k+slack: continue
                pairs.update((I,J) for J in JJ)
    return sorted(pairs)

def profiles(b):
    def gen(n,t):
        if n==1: yield (t,); return
        for i in range(t+1):
            for tail in gen(n-1,t-i): yield (i,)+tail
    for z in gen(b,4):
        d=(1+z[0],)+z[1:-1]+(1+z[-1],)
        if d<=d[::-1]: yield d

def construct(k,d):
    w=[k-x for x in d]; b=len(w); q=min(range(1,b-1),key=w.__getitem__)
    offsets=[0]+list(accumulate(w)); n=offsets[-1]
    groups=[tuple(range(offsets[i],offsets[i+1])) for i in range(b)]
    group=[i for i in range(b) for _ in groups[i]]
    top=1; cl=[[1]]
    def var():
        nonlocal top
        top+=1
        return top
    def add(*c):
        if 1 not in c: cl.append([x for x in c if x!=-1])
    def gate(x,y,z):
        if x==1 or (y==1 and z==1): return 1
        if y==-1 or z==-1 or y==-z or x in (y,z): return x
        if x==-1 and y==1:return z
        if x==-1 and (z==1 or y==z):return y
        t=var()
        add(-x,t);add(-y,-z,t);add(-t,x,y);add(-t,x,z)
        return t
    bits=[[((1 if j==v-offsets[q] else -1) if group[v]==q else var())
           for j in range(w[q])] for v in range(n)]
    E={}
    for i,j in [(i,i+1) for i in range(b-1)]+[(0,b-1)]:
        for x in groups[i]:
            for y in groups[j]:
                if i==q: E[x,y]=bits[y][x-offsets[q]];continue
                if j==q: E[x,y]=bits[x][y-offsets[q]];continue
                e=E[x,y]=var()
                for s,t in zip(bits[x],bits[y]):
                    if i==0 and j==b-1: add(-e,-s,-t)
                    elif j<=q: add(-e,s,-t)
                    else:add(-e,-s,t)

    for V in [groups[0]+groups[1]+groups[-1],groups[0]+groups[-2]+groups[-1]]+[
            groups[i]+groups[i+1] for i in range(1,b-2)]:
        @lru_cache(None)
        def path(i,j,s,r):
            if j-i+1<s:return -1
            if s==1 or group[V[i]]==group[V[j]]:return 1
            red=-E.get((V[i],V[j]),1)
            if r:return gate(path(i+1,j,s,1),red,path(i,j-1,s-1,0))
            return gate(path(i,j-1,s,0),red,path(i+1,j,s-1,1))
        for t in range(len(V)):
            add(-path(t,len(V)-1,k+1,0));add(-path(0,t,k+1,1))
        path.cache_clear()

    # For every real interface add short explicit staircases. Their
    # omitted edges lie in one red clique and hence need no literals.
    for i,j in [(i,i+1) for i in range(b-1)]+[(0,b-1)]:
        for A,B in ((groups[i],groups[j][::-1]),(groups[j][::-1],groups[i])):
            for t in range(1,7):
                p=(t+2)//2;r=(t+1)//2
                lim=len(B if t%2 else A)+t-k
                if lim < (r if t%2 else p): continue
                for X in combinations(A if t%2 else A[:lim],p):
                    for Y in combinations(B[:lim] if t%2 else B,r):
                        add(*(E[tuple(sorted((X[(h+1)//2],Y[h//2])))] for h in range(t)))

    # Propagate necessary cut conditions directly to membership bits.
    # Labels can be larger than exact reach, but along any blue path
    # from Q its anchor bit must be present at the other end.
    n0=len(cl)
    for i in range(b):
        if i==q:continue
        lo,hi=sorted((i,q))
        for X,Y in rectangles(k,w[lo],w[hi],sum(d[lo+1:hi]),hi==lo+1,18):
            if lo==q:
                add(*(bits[groups[i][-1-y]][x] for x in X for y in Y))
            else:
                add(*(bits[groups[i][x]][w[q]-1-y] for x in X for y in Y))
    for X,Y in rectangles(k,w[0],w[-1],sum(d[1:-1]),False,18):
        add(*(-E[groups[0][x],groups[-1][-1-y]] for x in X for y in Y))
    return cl,bits,w,q,len(cl)-n0

def certify(k,w,q,M):
    b=len(w); group=[i for i in range(b) for _ in range(w[i])];n=len(group)
    B=np.zeros((n,n),dtype=object)
    for i,j in combinations(range(n),2):
        u,v=group[i],group[j];x,y=M[i],M[j]
        if u==v:z=False
        elif (u,v)==(0,b-1):z=not(x&y)
        elif v!=u+1:z=True
        elif v<=q:z=not(y&~x)
        else:z=not(x&~y)
        B[i,j]=int(z)
    D={(i,j):1-B[i,j] for i,j in combinations(range(n),2)}
    F=D.copy()
    for s in range(3,k+2):
        D,F=({(i,j):(1-B[i,j])*sum(F[h,j] for h in range(i+1,j)) for i,j in D},
             {(i,j):(1-B[i,j])*sum(D[i,h] for h in range(i+1,j)) for i,j in F})
    P=np.linalg.matrix_power(B,b-1)
    return sum(D.values()),sum(F.values()),int(np.sum(P*B)),int(np.sum(P))

start=time.monotonic()
for k in (11,12):
    unresolved=[];excluded=[]
    for d in sorted(profiles(5),key=lambda d:(-max(d[1:-1]),d)):
        cl,bits,w,q,nextra=construct(k,d)
        with Solver(name='cadical195',bootstrap_with=cl) as sol:
            sol.conf_budget(14000)
            res=sol.solve_limited()
            if res:
                pos={v for v in sol.get_model() if v>0}
                M=[sum(1<<j for j,t in enumerate(row) if t in pos) for row in bits]
                counts=certify(k,w,q,M)
                print("HIT",k+1,len(w),w,q,
                      [M[sum(w[:i]):sum(w[:i+1])] for i in range(len(w))],counts,flush=True)
                assert counts[:3]==(0,0,0)
                raise SystemExit
        (unresolved if res is None else excluded).append(d)
        if time.monotonic()-start>120*(k-10):break
    print("k",k,"excluded",excluded,"unknown",len(unresolved),
          "untested",38-len(unresolved)-len(excluded),
          "elapsed",round(time.monotonic()-start,1),flush=True)
```
