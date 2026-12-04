```python
from itertools import combinations
from functools import lru_cache
from collections import Counter
from time import monotonic
import numpy as np
from pysat.solvers import Cadical195
from pysat.formula import IDPool
from pysat.card import CardEnc, EncType

start = monotonic()
deadline = start + 255
P = (0,9,1,8,2,7,3,6,4,5)
paths = (P,tuple(9-i for i in P))

# (6,9): keep BOTH anchors, all common vertices, all exceptions Z,
# and the entire good red clique G+a. Delete only the opposite
# good clique B. Since every deleted B is RED to b, b still has
# its FULL blue degree 25..27 in this projection.
#
# Around b the cyclic order is b,H,a,K. Its H9 has level 0, a has
# level 1, and its K6 has level 2. Any blue neighbor in G sees both
# cliques, so it has level 1. The extreme level 2 must contain 1..3
# exceptions in addition to K, even after deleting B.
#
# Use a fixed numerical order for every red and blue pattern. The
# variables below identify TYPES at those positions; unlike a fixed
# base-word query, one UNSAT covers every compatible order of Z and G.

def cert(B):
    n=len(B)
    @lru_cache(None)
    def f(i,j,low,k):
        if not k: return 1
        if j-i<=k: return 0
        if low: return sum(f(i,h,False,k-1) for h in range(i+1,j) if not B[i,h])
        return sum(f(h,j,True,k-1) for h in range(i+1,j) if not B[h,j])
    A=np.triu(B.astype(np.int64),1)
    return tuple(sum(f(i,j,side,8) for i,j in combinations(range(n),2) if not B[i,j])
                 for side in (False,True))+(int(((A@A@A@A)*A).sum()),)

class Marginal:
    def __init__(self,m,g,a,b):
        missing=23-m-g
        self.n=n=40-missing
        self.a=a; self.b=b
        self.m=m; self.g=g
        V=range(n); self.s=s=Cadical195(); p=IDPool()
        self.edge=e=[[0]*n for _ in V]
        for x,y in combinations(V,2): e[x][y]=e[y][x]=p.id()
        self.T=T=p.id(); s.add_clause([T])
        def cl(*xs):
            if T not in xs: s.add_clause([z for z in xs if z!=-T])
        def bound(xs,lo,hi):
            lo-=xs.count(T); hi-=xs.count(T)
            ls=[z for z in xs if abs(z)!=T]
            if lo>len(ls) or hi<0: cl(); return
            if lo>0: s.append_formula(CardEnc.atleast(ls,bound=lo,vpool=p,
                                                       encoding=EncType.seqcounter).clauses)
            if hi<len(ls): s.append_formula(CardEnc.atmost(ls,bound=hi,vpool=p,
                                                           encoding=EncType.seqcounter).clauses)
        def one(xs):
            cl(*xs)
            for x,y in combinations(xs,2): cl(-x,-y)
        # H,K,Z,G; boundaries a,b have no type variable.
        D=[x for x in V if x not in (a,b)]
        d=self.d={}
        for x in D:
            inside=a<x<b
            for typ in 'HKZG':
                d[x,typ]=(-T if (typ=='H' and inside or typ=='K' and not inside)
                          else p.id())
            one([d[x,k] for k in 'HKZG'])
        for typ,size in (('H',9),('K',6),('Z',m),('G',g)):
            bound([d[x,typ] for x in D],size,size)
        cl(e[a][b])
        for x in D:
            for k in 'KH':
                cl(-d[x,k],e[a][x]); cl(-d[x,k],e[b][x])
            cl(-d[x,'G'],-e[a][x])
            cl(-d[x,'Z'],-e[a][x],-e[b][x])
        for x,y in combinations(D,2):
            for h,k in (('H','H'),('K','K'),('Z','K'),('K','Z'),('G','G')):
                cl(-d[x,h],-d[y,k],-e[x][y])
        for x in V:
            bound([e[x][y] for y in V if x!=y],
                  25 if x==b else 25-missing if x==a else 0,27)
        # b-neighborhood levels as above. At a their order is reversed.
        for w,z,low,high in ((b,a,'H','K'),(a,b,'K','H')):
            seq=list(range(w+1,n))+list(range(w))
            lab={x:([ -T,T,-T ] if x==z else [p.id() for _ in range(3)])
                 for x in seq}
            for x in D:
                ls=lab[x]
                cl(-e[w][x],*ls)
                for v in ls: cl(-v,e[w][x])
                for i,j in combinations(ls,2): cl(-i,-j)
                cl(-d[x,low],ls[0]); cl(-d[x,high],ls[2])
                if w==b: cl(-d[x,'G'],-e[w][x],ls[1])
            for i in range(3):
                bound([lab[x][i] for x in seq],
                      7 if w==b else 0,9)
            for x,y in combinations(seq,2):
                cl(-e[x][y],-lab[x][2],-e[w][y])
                cl(-e[x][y],-e[w][x],-lab[y][0])
                cl(-e[x][y],-lab[x][1],-lab[y][1])
        # Every G sees at least one earlier H and one later K in
        # cyclic order starting at b, even if G is red to BOTH anchors.
        # This is precisely the anchor-a good class, on either arc.
        rb=lambda x:(x-b)%n
        for x in D:
            for h,wantlater in (('K',True),('H',False)):
                ls=[]
                for y in D:
                    if y==x or d[y,h]==-T: continue
                    if (rb(y)>rb(x))!=wantlater:
                        cl(-d[x,'G'],-d[y,h],-e[x][y])
                    else:
                        z=p.id()
                        cl(-z,e[x][y]); cl(-z,d[y,h])
                        ls.append(z)
                cl(-d[x,'G'],*ls)
        # If G+a is a full nine-clique, every other vertex sees it;
        # similarly every vertex not in H sees H. This clause does
        # not prescribe which member it sees.
        for h in ('H','G'):
            if h=='G' and g!=8: continue
            for x in D:
                ls=([e[a][x]] if h=='G' else [])
                for y in D:
                    if x==y or d[y,h]==-T: continue
                    z=p.id()
                    cl(-z,d[y,h]); cl(-z,e[x][y]); ls.append(z)
                cl(d[x,h],*ls)

        W={(i,j):p.id() for i,j in combinations(V,2) if j-i>=2}
        for i,k,j in combinations(V,3):
            cl(-e[i][k],-e[k][j],W[i,j])
            if k-i>=2 and j-k>=2: cl(-W[i,k],-W[k,j],-e[i][j])
        L,R={},{}
        for width in range(1,n):
            for i in range(n-width):
                j=i+width
                for d0,opp,left in ((L,R,True),(R,L,False)):
                    old=(i,j-1) if left else (i+1,j)
                    flip=(i+1,j) if left else (i,j-1)
                    for k in range(2,min(10,width+1)+1):
                        rhs=[] if k==10 else [p.id()]
                        if rhs: d0[i,j,k]=rhs[0]
                        if (*old,k) in d0: cl(-d0[*old,k],*rhs)
                        if k==2: cl(e[i][j],*rhs)
                        elif (*flip,k-1) in opp: cl(e[i][j],-opp[*flip,k-1],*rhs)

    def query(self,budget):
        self.s.conf_budget(budget)
        ans=self.s.solve_limited()
        if ans:
            model=set(self.s.get_model())
            t=''.join('a' if x==self.a else 'b' if x==self.b else
                      next(h for h in 'HKZG' if self.d[x,h] in model)
                      for x in range(self.n))
            B=np.array([[i!=j and self.edge[i][j] in model
                         for j in range(self.n)] for i in range(self.n)])
            assert cert(B)==(0,0,0)
            return True,t
        return ans,None

# The preceding exact census excluded m>=10; 7,8,9 remain. A full
# (u,v) can yield several smaller anchor positions after dropping
# one good class. To exclude it, ALL possible deletions for that
# class must fail. B's analogous marginal is obtained by reflection,
# not by a cyclic shift. We start with the narrowest two arcs.
positions={(u,v) for u,v in combinations(range(40),2)
           if u+v<=39 and v-u-1>=6 and 39-v+u>=9}
def fits(u,v,n,a,b):
    return min(u-a,v-u-b+a,39-v-(n-1-b))>=0
def keys(m,g,u,v):
    n=17+m+g
    return {(m,g,a,b) for a,b in combinations(range(n),2)
            if b-a-1>=6 and n-1-b+a>=9 and fits(u,v,n,a,b)}
splits=[(m,g,23-m-g) for m in (7,8,9)
        for g in range(9) if 0<=23-m-g<=8]
priorities=sorted(positions,key=lambda uv:(min(uv[1]-uv[0]-7,30-uv[1]+uv[0]),
                                          uv[0],uv[1]))
tasks=[]
for u,v in priorities:
    for m,g,h in splits:
        ra=keys(m,g,u,v)
        rb=keys(m,h,39-v,39-u)
        tasks.append(((u,v,m,g,h),ra,rb))
status={}; witness={}; hist=Counter()
pool={}
def perform(k,budget):
    if k in status and status[k] is not None: return
    if monotonic()>deadline-1: return
    m,g,a,b=k
    obj=Marginal(m,g,a,b)
    z,t=obj.query(budget)
    obj.s.delete()
    status[k]=z; hist[(budget,str(z))]+=1
    if z and (m,g) not in witness: witness[m,g]=t

# Use cheap clauses first on the tightly packed arc, while also
# testing a few interior cuts; do not retain hundreds of solvers.
for ix,(task,ra,rb) in enumerate(tasks):
    if monotonic()>deadline-2: break
    u,v,m,g,h=task
    if min(v-u-7,30-v+u)>1: continue
    for side in sorted((ra,rb),key=len):
        if any(status.get(k) is True for k in side): continue
        for k in sorted(side,key=lambda k:(min(k[3]-k[2]-7,17+k[0]+k[1]-10-k[3]+k[2]),
                                           k[2],k[3])):
            if k not in status: perform(k,600)
            if monotonic()>deadline-2 or status.get(k) is True: break
        if all(status.get(k) is False for k in side): break
    if ix%60==0:
        print("split",task,"compressed positions tried",len(status),
              "elapsed",round(monotonic()-start,1),flush=True)

# Spend residual time on the nearest-to-exclusion marginal.
while monotonic()<deadline-2:
    candidates=[]
    for task,ra,rb in tasks:
        if any(all(status.get(k) is False for k in side) for side in (ra,rb)): continue
        for side in (ra,rb):
            if any(status.get(k) is True for k in side): continue
            rest=[k for k in side if status.get(k) is not False and k not in pool]
            if rest: candidates.append((len([k for k in side if status.get(k) is not False]),min(rest)))
    if not candidates: break
    _,k=min(candidates)
    pool[k]=1
    perform(k,3200)

ruled=set(); ruled_splits=Counter(); full_open=Counter()
for uv in positions:
    ss=[(task,ra,rb) for task,ra,rb in tasks if task[:2]==uv]
    excluded=0
    for task,ra,rb in ss:
        if any(all(status.get(k) is False for k in side) for side in (ra,rb)):
            excluded+=1; ruled_splits[task[2:]]+=1
        elif all(any(status.get(k) is True for k in side) for side in (ra,rb)):
            full_open[task[2:]]+=1
    if excluded==len(ss): ruled.add(uv)
print("compressed marginal statuses",dict(Counter(str(v) for v in status.values())),
      "queries",dict(hist),"example feasible PROJECTION type words",witness,flush=True)
print("proven (m,#A,#B) split-position exclusions",dict(ruled_splits),
      "separate marginal compatibilities",dict(full_open),
      "full positions excluded by this run alone",len(ruled),sorted(ruled),
      "elapsed",round(monotonic()-start,1),flush=True)
```
