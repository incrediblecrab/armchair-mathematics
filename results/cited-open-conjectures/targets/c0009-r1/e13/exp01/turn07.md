```python
from functools import lru_cache
from collections import Counter
import time
from pysat.solvers import Solver

# W[u,v] means there is a blue transversal between the two
# end-neighbor cliques. A single shared W must work for all endpoints.
# Unlike testing individual endpoint pairs, this couples all forced
# interior connections before the closing edges are chosen.
@lru_cache(None)
def words(k,n):
    G={():0}
    out=[]
    for mask in range(1,1<<n):
        I=tuple(i for i in range(n) if mask>>i&1)
        g=len(I)
        for t,i in enumerate(I,1):
            if 2*t+n-i-1>k:
                g=max(g,k+1-t)
                break
        G[I]=g
        p=max(G[I[:j]+I[j+1:]] for j in range(len(I)))
        out.append((I,g,p))
    return out

@lru_cache(None)
def rectangles(k,m,n,H,cap):
    # With no U-to-V connection between S and T, expansion from
    # their outside ends gives gain(S)+gain(T)<=k+H.
    groups={}
    for J,g,p in words(k,n):
        groups.setdefault((len(J),g,p),[]).append(J)
    out=[]
    for I,g,p in words(k,m):
        for (t,h,q),JJ in groups.items():
            if len(I)*t<=cap and max(p+h,g+q)<=k+H<g+h:
                out.extend((I,J) for J in JJ)
    return out

class CNF:
    def __init__(self):self.n=1;self.cl=[[1]]
    def var(self):self.n+=1;return self.n
    def add(self,*l):
        if 1 not in l:self.cl.append([v for v in l if v!=-1])
    def gate(self,x,y,z):
        if x==1 or y==z==1:return 1
        if y==-1 or z==-1 or x in (y,z) or y==-z:return x
        if x==-1 and y==1:return z
        if x==-1 and (z==1 or y==z):return y
        t=self.var()
        self.add(-x,t);self.add(-y,-z,t);self.add(-t,x,y);self.add(-t,x,z)
        return t

def terminal(f,k,z,a):
    # a[x,u] from the outside end to its neighbor in local increasing
    # order; z[x,y] between ends, both numbered outside-in.
    l=len(z);m=len(a[0]);r=len(z[0]);n=l+m+r
    G=[0]*l+[1]*m+[2]*r
    E={}
    for i in range(l):
        for u in range(m):E[i,l+u]=a[i][u]
        for j in range(r):E[i,n-1-j]=z[i][j]
    @lru_cache(None)
    def path(i,j,s,rev):
        if j-i+1<s:return -1
        if s==1 or G[i]==G[j]:return 1
        red=-E.get((i,j),1)
        if rev:return f.gate(path(i+1,j,s,1),red,path(i,j-1,s-1,0))
        return f.gate(path(i,j-1,s,0),red,path(i+1,j,s-1,1))
    for i in range(n):
        f.add(-path(i,n-1,k+1,0));f.add(-path(0,i,k+1,1))
    path.cache_clear()
    # Explicit short clauses INCLUDING paths that change interfaces.
    # After a crossing prefix a path may finish with a clique-only
    # tail. As soon as this is possible longer clauses are redundant.
    seen=set()
    def dfs(v,lo,hi,go_right,edges):
        need=k-len(edges)
        if hi-lo+1<need:return
        if sum(G[h]==G[v] for h in range(lo,hi+1))>=need:
            if edges:seen.add(tuple(sorted(edges)))
            return
        if len(edges)>=4:return
        for y in range(lo,hi+1):
            newlo,newhi=(lo,y-1) if go_right else (y+1,hi)
            if newhi-newlo+1<need-1:continue
            e=E.get((min(v,y),max(v,y)))
            if e is not None:dfs(y,newlo,newhi,not go_right,edges+(e,))
    for i in range(n):
        dfs(i,i+1,n-1,True,())
        dfs(i,0,i-1,False,())
    f.cl.extend(seen)

def build(k,d):
    l,u,H,v,r=d
    L,U,V,R=k-l,k-u,k-v,k-r
    f=CNF()
    def matrix(m,n):return [[f.var() for _ in range(n)] for _ in range(m)]
    A,C,Z,W=matrix(L,U),matrix(R,V),matrix(L,R),matrix(U,V)
    terminal(f,k,Z,A)
    terminal(f,k,list(zip(*Z)),C)
    rec=rectangles(k,U,V,H,36)
    for I,J in rec:f.add(*(W[i][j] for i in I for j in J))
    for I,J in rectangles(k,L,R,6-l-r,36):
        f.add(*(-Z[i][j] for i in I for j in J))
    # No blue chain x-u-v-y may have a blue closing edge x-y.
    # Factor the same forbidden quadruples in both directions.
    for B,D,T,M in ((A,C,Z,W),(C,A,list(zip(*Z)),list(zip(*W)))):
        for i,row in enumerate(B):
            for j,col in enumerate(zip(*M)):
                p=f.var()
                for x,y in zip(row,col):f.add(-x,-y,p)
                for h in range(len(D)):f.add(-p,-D[h][j],-T[i][h])
    return f,len(rec)

def profiles(b):
    def gen(n,t):
        if n==1:yield (t,);return
        for i in range(t+1):
            for d in gen(n-1,t-i):yield (i,)+d
    for z in gen(b,4):
        d=(z[0]+1,)+z[1:-1]+(z[-1]+1,)
        if d<=d[::-1]:yield d

def key(d):
    t=(d[0],d[1],sum(d[2:-2]),d[-2],d[-1])
    return min(t,t[::-1])

old={(1,0,4,0,1),(1,0,2,0,3),(1,0,1,0,4),(1,0,1,1,3),
     (1,0,1,3,1),(1,0,0,0,5),(1,0,0,1,4),(1,0,0,2,3),
     (1,0,0,3,2),(1,0,0,4,1),(1,1,0,0,4),(2,0,0,0,4)}
for k in (11,12):
    start=time.monotonic()
    excluded=set(old)
    if k==12:excluded.add((1,0,2,2,1))
    todo=sorted({key(d) for d in profiles(5)}-excluded)
    new=[];relaxed=[];unknown=[]
    for p in sorted(todo,key=lambda t:(t[2],t)):
        f,nr=build(k,p)
        with Solver(name='cadical195',bootstrap_with=f.cl) as s:
            s.conf_budget(38000)
            res=s.solve_limited()
        if res is False:excluded.add(p);new.append(p)
        elif res is True:relaxed.append(p)
        else:unknown.append(p)
        if time.monotonic()-start>122:break
    print("k",k,"new exclusions",new,"SAT only in shadow relaxation",relaxed,
          "unknown",len(unknown),"untried",len(todo)-len(new)-len(relaxed)-len(unknown),
          "elapsed",round(time.monotonic()-start,1),flush=True)
    for b in (5,6,7):
        print("k,b",k,b,"profiles excluded cumulatively",
              sum(key(d) in excluded for d in profiles(b)),"of",len(list(profiles(b))),
              flush=True)
```
