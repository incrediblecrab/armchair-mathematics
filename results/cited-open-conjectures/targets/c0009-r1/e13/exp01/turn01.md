```python
from pathlib import Path
import tempfile
work = Path(tempfile.mkdtemp(prefix="reflect47_", dir="."))
print("WORK", work, flush=True)
src = r'''
from functools import lru_cache
from itertools import accumulate
from collections import Counter
import time
import numpy as np
from pysat.solvers import Solver

def deficits(b, total=6):
    def gen(n, t):
        if n == 1:
            yield (t,)
        else:
            for x in range(t+1):
                for rest in gen(n-1,t-x):
                    yield (x,)+rest
    # An end of width k must have its outside vertex blue to every
    # vertex of both the neighboring clique and the opposite end.
    # The remaining b-1 cliques necessarily have a blue transversal:
    # at each interface reachable starts can lose at most the deficit
    # of the next clique, since unreachable vertices and reachable
    # predecessors together form a red clique.
    for d in gen(b,total-2):
        d=(d[0]+1,)+d[1:-1]+(d[-1]+1,)
        if d <= d[::-1]:
            yield d

class Formula:
    def __init__(self):
        self.n=1
        self.cl=[[1]]
    def var(self):
        self.n+=1
        return self.n
    def add(self,*lits):
        s=set(lits)
        if 1 in s or any(-x in s for x in s):
            return
        s.discard(-1)
        self.cl.append(sorted(s))
    def gate(self,x,y,z):
        # x OR (y AND z)
        if x==1 or (y==1 and z==1): return 1
        if y==-1 or z==-1 or y==-z or x==y or x==z: return x
        if x==-1 and y==1: return z
        if x==-1 and (z==1 or y==z): return y
        t=self.var()
        self.add(-x,t)
        self.add(-y,-z,t)
        self.add(-t,x,y)
        self.add(-t,x,z)
        return t

def instance(k,d,rect=True):
    w=tuple(k-x for x in d)
    b=len(w); a=k+1
    q=min(range(1,b-1),key=w.__getitem__)
    cut=[0]+list(accumulate(w))
    blocks=[tuple(range(cut[i],cut[i+1])) for i in range(b)]
    group=[i for i in range(b) for _ in blocks[i]]
    f=Formula()
    bits=[tuple((1 if j==v-cut[q] else -1) if group[v]==q else f.var()
                for j in range(w[q])) for v in range(cut[-1])]
    E={}
    for i in range(b):
        for j in range(i+1,b):
            ends=(i,j)==(0,b-1)
            if not ends and j!=i+1: continue
            for u in blocks[i]:
                for v in blocks[j]:
                    e=E[u,v]=f.var()
                    for x,y in zip(bits[u],bits[v]):
                        if ends: f.add(-e,-x,-y)
                        elif j<=q: f.add(-e,x,-y)
                        else: f.add(-e,-x,y)

    @lru_cache(None)
    def atleast(word,s):
        if s<=0: return 1
        if s>len(word): return -1
        return f.gate(atleast(word[:-1],s),word[-1],atleast(word[:-1],s-1))

    if rect:
        for i,j in [(i,i+1) for i in range(b-1)]+[(0,b-1)]:
            ends=(i,j)==(0,b-1)
            for h in range(w[q]):
                X=tuple(bits[u][h]*(1 if ends or i>=q else -1) for u in blocks[i])
                Y=tuple(bits[v][h]*(1 if ends or j<=q else -1) for v in reversed(blocks[j]))
                # X and Y are read from the outside of this rectangle.
                # With s marked vertices on each side one may end at
                # the sth mark on either side and use its entire tail.
                for U,V in ((X,Y),(Y,X)):
                    for s in range(1,min(len(U),len(V),(k+2)//2)+1):
                        n=min(len(U),len(U)-k+2*s-1)
                        if n>=s: f.add(-atleast(U[:n],s),-atleast(V,s))

    regions=[blocks[0]+blocks[1]+blocks[-1],
             blocks[0]+blocks[-2]+blocks[-1]]
    regions += [blocks[i]+blocks[i+1] for i in range(1,b-2)]
    for verts in regions:
        @lru_cache(None)
        def path(i,j,l,rev):
            if j-i+1<l: return -1
            if l==1 or group[verts[i]]==group[verts[j]]: return 1
            u,v=verts[i],verts[j]
            red=-E.get((u,v),1)
            if not rev:
                keep=path(i,j-1,l,False)
                if red==-1: return keep
                return f.gate(keep,red,path(i+1,j,l-1,True))
            keep=path(i+1,j,l,True)
            if red==-1: return keep
            return f.gate(keep,red,path(i,j-1,l-1,False))
        for t in range(len(verts)):
            f.add(-path(t,len(verts)-1,a,False))
            f.add(-path(0,t,a,True))
        path.cache_clear()
    return f,bits,w,q

def certify(k,w,q,masks):
    b=len(w); n=sum(w)
    g=[i for i,s in enumerate(w) for _ in range(s)]
    B=np.zeros((n,n),dtype=object)
    for u in range(n):
        for v in range(u+1,n):
            i,j=g[u],g[v]; x,y=masks[u],masks[v]
            if i==j: blue=False
            elif (i,j)==(0,b-1): blue=(x&y)==0
            elif j!=i+1: blue=True
            elif j<=q: blue=(y&~x)==0
            else: blue=(x&~y)==0
            B[u,v]=int(blue)
    # Count by exact first two vertices, extending only inside them.
    D={(i,j):1-int(B[i,j]) for i in range(n) for j in range(i+1,n)}
    F=D.copy()
    for l in range(3,k+2):
        D,F=({(i,j):(1-int(B[i,j]))*sum(F[t,j] for t in range(i+1,j))
              for i,j in D},
             {(i,j):(1-int(B[i,j]))*sum(D[i,t] for t in range(i+1,j))
              for i,j in F})
    P=np.linalg.matrix_power(B,b-1)
    return sum(D.values()),sum(F.values()),int(np.sum(B*P)),int(np.sum(P))

def run(k,d,budget,engine="g4"):
    f,bits,w,q=instance(k,d)
    with Solver(name=engine,bootstrap_with=f.cl) as solver:
        solver.conf_budget(budget)
        ans=solver.solve_limited()
        if ans:
            positive=set(x for x in solver.get_model() if x>0)
            masks=[sum((1<<h) for h,t in enumerate(row) if t in positive)
                   for row in bits]
            counts=certify(k,w,q,masks)
            print("CANDIDATE",k+1,len(w),w,"Q",q,"ordered masks",
                  [masks[sum(w[:i]):sum(w[:i+1])] for i in range(len(w))],
                  "counts (direct,reflected,cycle,blue paths)",counts,flush=True)
            assert counts[:3]==(0,0,0)
        return ans
'''
(work/"search.py").write_text(src)
exec(src)
start=time.monotonic()
for k in (11,12):
    unresolved=[]; c=Counter()
    for d in sorted(deficits(5),key=lambda d:(-max(d[1:-1]),d)):
        r=run(k,d,1800)
        c[str(r)]+=1
        if r is True: break
        if r is None: unresolved.append(d)
    print("b=5 k=",k,dict(c),"unresolved deficits",unresolved,
          "elapsed",round(time.monotonic()-start,1),flush=True)
    (work/f"unknown_{k}_5.txt").write_text(repr(unresolved))
    if c["True"]: break
```
