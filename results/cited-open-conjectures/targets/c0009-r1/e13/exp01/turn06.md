```python
from functools import lru_cache
from itertools import combinations
from collections import Counter
import time
from pysat.solvers import Solver

# Collapse only the gap between the two end-neighbor cliques U,V.
# Keep the real interfaces A-U, C-V, A-C and exact red paths on
# both terminal triples. For x in A, let S=N_U(x) and let T be
# the union of N_V(y) over BLUE closing neighbors y of x in C.
# No blue transversal across the interior can go from S to T.
# This uses all closing neighbors simultaneously, not just the
# largest individual neighborhood. Repeat from C.
class Formula:
    def __init__(self):
        self.n=1
        self.cl=[[1]]
        self.cache={}
    def new(self):
        self.n+=1
        return self.n
    def add(self,*l):
        if 1 not in l:self.cl.append([v for v in l if v!=-1])
    def op(self,and_,seq):
        seq=set(seq)
        z=1 if and_ else -1
        if -z in seq or any(-v in seq for v in seq):return -z
        seq.discard(z)
        if not seq:return z
        if len(seq)==1:return next(iter(seq))
        key=(and_,tuple(sorted(seq)))
        if key in self.cache:return self.cache[key]
        t=self.cache[key]=self.new()
        if and_:
            for v in seq:self.add(-t,v)
            self.add(t,*(-v for v in seq))
        else:
            for v in seq:self.add(t,-v)
            self.add(-t,*seq)
        return t
    def gate(self,x,y,z):
        if x==1 or (y==1 and z==1):return 1
        if y==-1 or z==-1 or x in (y,z) or y==-z:return x
        if x==-1:return self.op(True,(y,z))
        if y==1:return self.op(False,(x,z))
        if z==1:return self.op(False,(x,y))
        t=self.new()
        self.add(-x,t);self.add(-y,-z,t);self.add(-t,x,y);self.add(-t,x,z)
        return t
    def gain(self,k,W):
        w=len(W)
        tab=[[1]+[-1]*w]
        for x in W:
            p=tab[-1]
            tab.append([1]+[self.gate(p[s],x,p[s-1]) for s in range(1,w+1)])
        pref=[-1]*(k+1)
        for t in range(1,w+1):
            n=min(w,w-k+2*t-1)
            if n>=t:pref[t]=tab[n][t]
        for t in range(1,k+1):
            pref[t]=self.op(False,(pref[t],pref[t-1]))
        return [1]+[self.op(False,(tab[w][s] if s<=w else -1,pref[k+1-s]))
                    for s in range(1,k+1)]

def profiles(b):
    def gen(n,t):
        if n==1:yield (t,);return
        for i in range(t+1):
            for d in gen(n-1,t-i):yield (i,)+d
    for z in gen(b,4):
        d=(z[0]+1,)+z[1:-1]+(z[-1]+1,)
        if d<=d[::-1]:yield d

def key(d):
    p=d[0],d[1],sum(d[2:-2]),d[-2],d[-1]
    return min(p,p[::-1])

def build(k,p):
    l,u,H,v,r=p
    L,U,V,R=k-l,k-u,k-v,k-r
    f=Formula()
    # Row indices on both ends run from the outside inward. In U
    # indices are increasing, and in V they are decreasing: these
    # are precisely the outside-to-inside orders of the U,V gap.
    A=[[f.new() for t in range(U)] for i in range(L)]
    C=[[f.new() for t in range(V)] for j in range(R)]
    Z=[[f.new() for j in range(R)] for i in range(L)]
    for P,Q,B,z in ((L,R,A,Z),(R,L,C,list(map(list,zip(*Z))))):
        m=len(B[0])
        # Triple ordered as end, its inner neighbor, opposite end.
        # Reflect the entire triple for the right-end application.
        def block(i):return 0 if i<P else 1 if i<P+m else 2
        n=P+m+Q
        @lru_cache(None)
        def path(i,j,s,rev):
            if j-i+1<s:return -1
            g,h=block(i),block(j)
            if s==1 or g==h:return 1
            red=(-B[i][j-P] if (g,h)==(0,1) else
                 -z[i][n-1-j] if (g,h)==(0,2) else -1)
            if rev:return f.gate(path(i+1,j,s,1),red,path(i,j-1,s-1,0))
            return f.gate(path(i,j-1,s,0),red,path(i+1,j,s-1,1))
        for i in range(n):
            f.add(-path(i,n-1,k+1,0));f.add(-path(0,i,k+1,1))
        path.cache_clear()
    # Immediate short clauses for exact red paths on the three interfaces.
    for M in ([line[::-1] for line in A],[line[::-1] for line in C],Z):
        for E in (M,list(zip(*M))):
            a,c=len(E),len(E[0])
            for t in range(1,6):
                h=(t+2)//2;j=(t+1)//2
                n=min(c if t%2 else a,(c if t%2 else a)+t-k)
                if n<(j if t%2 else h):continue
                for X in combinations(range(a if t%2 else n),h):
                    for Y in combinations(range(n if t%2 else c),j):
                        f.add(*(E[X[(i+1)//2]][Y[i//2]] for i in range(t)))

    for B,D,z in ((A,C,Z),(C,A,list(zip(*Z)))):
        gb=[f.gain(k,row) for row in B]
        gd=[f.gain(k,row) for row in D]
        for i,row in enumerate(B):
            # Direct redundant clauses avoid waiting for a union gate.
            for j in range(len(D)):
                for s in range(H+1,k+1):
                    f.add(-z[i][j],-gb[i][s],-gd[j][k+H+1-s])
            complement=[]
            for col in zip(*D):
                # Superset of the two-step blue neighborhood suffices.
                a=f.new()
                for x,y in zip(z[i],col):f.add(-x,-y,a)
                complement.append(a)
            gt=f.gain(k,complement)
            for s in range(H+1,k+1):
                f.add(-gb[i][s],-gt[k+H+1-s])
    return f

start=time.monotonic()
for k in (11,12):
    result={}; grouped={}
    for b in (5,6,7):
        for d in profiles(b):
            grouped.setdefault(key(d),[]).append(d)
    for p in sorted(grouped,key=lambda p:(-p[2],p)):
        f=build(k,p)
        with Solver(name='cadical195',bootstrap_with=f.cl) as sol:
            sol.conf_budget(18000)
            res=sol.solve_limited()
            result[p]=res
        if time.monotonic()-start>126*(k-10):break
    print("k",k,"compressed outcomes",dict(Counter(str(x) for x in result.values())),
          "untried",len(grouped)-len(result),"excluded compressed keys",
          [p for p,x in result.items() if x is False],flush=True)
    for b in (5,6,7):
        print("k,b",k,b,"profile multiplicities",
              dict(Counter(str(result.get(key(d),'untried')) for d in profiles(b))),
              "False=excluded, True=outer relaxation only",flush=True)
print("elapsed",round(time.monotonic()-start,1))
```
