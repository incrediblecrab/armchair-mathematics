```python
from math import comb,prod,exp,log
from functools import lru_cache as memo
from itertools import product
from collections import defaultdict, Counter
import random,time,numpy as np,sympy as sp
rng=random.Random(995355)
@memo(None)
def P(a):
    r=sum(a)
    if not r:return (1,)
    p=[0]*(r+2)
    if len(a)==r:p[r]=(-1)**r
    one=a.count(1);m=Counter(a[one:])
    # contract an arbitrary subset of edges of each tree, kill isolated vertices
    rows={():1}
    for size,num in m.items():
        for _ in range(num):
            rr=defaultdict(int)
            for s,v in rows.items():
                for j in range(1,size+1):rr[tuple(sorted(s+(j,)))]+=v*comb(size-1,j-1)
            rows=rr
    t=list(p)
    for s,v in rows.items():
        for o in range(one+1):
            b=(1,)*o+s; d=r-sum(b)
            if not d:continue
            u=v*comb(one,o)*(-1)**(d+1)
            for j,c in enumerate(P(b)):
                t[j]+=u*c;t[j+d+1]-=u*c
    # r monomial was added before prefix sums; only spread to unused index r+1
    for j in range(1,r+1):t[j]+=t[j-1]
    assert not t[r] and t[:r]==t[r-1::-1],(a,t)
    return tuple(t[:r])
@memo(None)
def gam(a):
    h=P(a);d=len(h)-1;g=[]
    for j in range(d//2+1):g.append(h[j]-sum(v*comb(d-2*i,j-i) for i,v in enumerate(g)))
    return g
def graph(r,edges):
    # weighted set partition DP by component of smallest vertex.  Component
    # weight is its weighted spanning tree count, computed by deletion of leaf
    # branch at smallest vertex via distinguished second vertex.
    adj=[[0]*r for i in range(r)]
    for i,j,w in edges:adj[i][j]=adj[j][i]=w
    @memo(None)
    def aa(i,S):
        if not S:return 0
        b=S&-S
        return adj[i][b.bit_length()-1]+aa(i,S^b)
    @memo(None)
    def tree(S):
        b=S&-S; i=b.bit_length()-1;T=S^b
        if not T:return 1
        e=T&-T;t=T^e;v=0;z=t
        while True:
            B=z|e
            v+=aa(i,B)*tree(B)*tree(S^B)
            if not z:return v
            z=(z-1)&t
    def rec(S,a,v):
        if not S:
            h=gam(tuple(sorted(a)))
            for j,c in enumerate(h):g[j]+=v*c
            return
        b=S&-S;T=S^b;z=T
        while True:
            B=z|b;w=tree(B)
            if w:rec(S^B,a+(B.bit_count(),),v*w)
            if not z:return
            z=(z-1)&T
    # keep partitions of sizes, rather than individual forest partitions
    @memo(None)
    def enum(S):
        if not S:return {():1}
        b=S&-S;T=S^b;z=T;o=defaultdict(int)
        while True:
            B=z|b;w=tree(B)
            if w:
                for a,v in enum(S^B).items():o[tuple(sorted(a+(B.bit_count(),)))]+=v*w
            if not z:return o
            z=(z-1)&T
    g=[0]*((r-1)//2+1)
    for a,v in enum((1<<r)-1).items():
        for j,c in enumerate(gam(a)):g[j]+=v*c
    return g
def chk(g,tag):
    global tests,near
    tests+=1
    d=len(g)-1
    l=(log(g[0])-log(g[-1]))/d
    rt=np.roots([exp(log(v)+i*l-log(g[0])) for i,v in reversed(list(enumerate(g)))])
    if max(abs(rt.imag)/(1e-100+abs(rt.real)))>1e-6:
        t=sp.Symbol("t"); f=sp.Poly.from_list(g[::-1],t)
        if sum(m for _,m in f.intervals())<d:
            print("EXACT HIT",tag,g,flush=True);raise SystemExit
    z=sorted(abs(rt))
    cl=min(v/u-1 for u,v in zip(z,z[1:]))
    if cl<near[0]:near=(cl,tag)
near=(1e9,None);tests=0;start=time.monotonic()
print('boolean 5 gamma',gam((1,)*5),'single tree 5 gamma',gam((5,)),flush=True)
while tests<10000 and time.monotonic()-start<225:
    r=rng.randint(5,11);p=rng.uniform(0.13,0.9)
    edges=[(i,j,rng.choice([1,1,1,2,3,7,30,300,10**5,10**15])) for i in range(r) for j in range(i) if rng.random()<p]
    chk(graph(r,edges),('bicircular',r,edges))
print('samples',tests,'closest',near)
```
