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
V = list(range(40))
edges = list(combinations(V, 2))
E = [[0]*40 for _ in V]
for i,(x,y) in enumerate(edges,1):
    E[x][y] = E[y][x] = i
pat = (0,9,1,8,2,7,3,6,4,5)

# If one arc has a red clique K of nine common neighbors, every
# vertex of the opposite arc D sees K. Write D in order a,D,b.
# If a-y and y-z are blue, z is a sink in D: a,y,z,h,k would
# otherwise close through a blue neighbor k of h in K. Dually,
# y-z and z-b blue force y to be a source in D.
#
# Q = common neighbors in D. A noncommon x seeing an earlier q
# is a sink, and is red to b (otherwise a,q,x,b,k is a blue C5).
# The corresponding sinks form a red clique together with b, so
# there are at most eight. Seeing a later q gives at most eight
# sources, red to a. Remaining noncommon vertices Z are red to Q.
# For |Q|=9, Z is empty; for |Q|=8, Z is a blue clique of size <=4.
def old_extreme(u,v,A):
    t = sorted(A)
    return any(39-j+(u<=j)+(v<=j)<=27 and i+(u>=i)+(v>=i)<=27
               for k,i in enumerate(t) for j in t[k+8:])

old, analytic = set(),set()
allbranches = set()
for u,v in edges:
    if (u,v)>(39-v,39-u): continue
    A,D = V[u+1:v],V[v+1:]+V[:u]
    fa,fd = old_extreme(u,v,A),old_extreme(u,v,D)
    for p in range(min(18,len(A))+1):
        for q in range(min(18,len(D))+1):
            if not (10<=p+q<=18 and (not p*q or max(p,q)<=9)): continue
            key = u,v,p,q
            allbranches.add(key)
            if ((not fa and ((p==9 and q) or p>=17)) or
                (not fd and ((q==9 and p) or q>=17))):
                old.add(key)
            if (p==9 and q in (8,9) and len(D)>q+16+(4 if q==8 else 0)
                or q==9 and p in (8,9) and len(A)>p+16+(4 if p==8 else 0)):
                analytic.add(key)
packed18={k for k in allbranches if (k[2]==18 and k[1]-k[0]==19)
          or (k[3]==18 and k[1]-k[0]==21)}
print("two-arc source/sink exclusions",len(analytic),
      "by (inside,outside)",sorted(Counter(k[2:] for k in analytic).items()),
      "new beyond the prior 126 and packed 21",len(analytic-old-packed18),
      flush=True)

def certificate(B):
    @lru_cache(None)
    def f(i,j,atlow,k):
        if not k: return 1
        if j-i<=k: return 0
        if atlow:
            return sum(f(i,h,False,k-1) for h in range(i+1,j) if not B[i,h])
        return sum(f(h,j,True,k-1) for h in range(i+1,j) if not B[h,j])
    A = np.triu(B.astype(np.int64),1)
    return tuple(sum(f(i,j,side,8) for i,j in edges if not B[i,j])
                 for side in (False,True)) + (int(((A@A@A@A)*A).sum()),)

class Packed9:
    def __init__(self,u,v,inner):
        self.key = u,v,inner
        L,R = V[u+1:v],V[v+1:]+V[:u]
        a,b,D,K = (v,u,R,L) if inner else (u,v,L,R)
        assert len(K)==9 and len(D)==29
        self.a,self.b,self.D,self.K = a,b,D,K
        self.s = s = Cadical195()
        self.pool = pool = IDPool(start_from=781)
        add = s.add_clause
        new = pool.id
        def bound(xs,lo,hi):
            if lo:
                s.append_formula(CardEnc.atleast(xs,bound=lo,vpool=pool,
                                                 encoding=EncType.seqcounter).clauses)
            if hi<len(xs):
                s.append_formula(CardEnc.atmost(xs,bound=hi,vpool=pool,
                                                encoding=EncType.seqcounter).clauses)
        add([E[a][b]])
        for i,j in combinations(K,2): add([-E[i][j]])
        for w in (a,b):
            for x in K: add([E[w][x]])
            bound([E[w][x] for x in D],15,17)
        for w in V:
            if w not in (a,b): bound([E[w][x] for x in V if x!=w],0,27)
        # Actual red-path clauses reduced using the fixed K9.
        KS = set(K)
        out = sorted(set(V)-KS)
        short = set()
        for z in (1,2):
            for kin in combinations(K,10-z):
                for outside in combinations(out,z):
                    t = sorted(kin+outside)
                    for rev in (False,True):
                        path = [t[9-k if rev else k] for k in pat]
                        short.add(tuple(sorted(E[x][y] for x,y in zip(path,path[1:])
                                               if x not in KS or y not in KS)))
        kept = set()
        for cl in sorted(short,key=lambda c:(len(c),c)):
            if not any(sub in kept for k in range(1,len(cl))
                       for sub in combinations(cl,k)):
                add(list(cl)); kept.add(cl)
        com,source,sink = {},{},{}
        for x in D:
            z = com[x] = new()
            add([-z,E[a][x]]); add([-z,E[b][x]])
            add([z,-E[a][x],-E[b][x]])
            source[x]=new(); sink[x]=new()
        bound(list(source.values()),0,9)
        bound(list(sink.values()),0,9)
        for h,others in ((source,a),(sink,b)):
            # Vertices in the clique h which are also red to the
            # corresponding anchor form a red clique of size <=8.
            xs=[]
            for x in D:
                z=new(); xs.append(z)
                add([-h[x],E[others][x],z])
            bound(xs,0,8)
        for y,z in combinations(D,2):
            e=E[y][z]
            add([-e,-source[z]]); add([-e,-sink[y]])
            add([-e,-E[a][y],sink[z]])
            add([-e,-E[b][z],source[y]])
            add([-e,-E[a][y],-E[b][z]])
        # Exact prefix cardinalities for arbitrary q assumptions.
        prev={}
        for i,x in enumerate(D,1):
            z=com[x]; cur={}
            for k in range(1,min(10,i)+1):
                t=cur[k]=new(); h=prev.get(k); j=prev.get(k-1)
                if h: add([-h,t])
                add(([-j] if k>1 else [])+[-z,t])
                add([-t,z]+([h] if h else []))
                if k>1: add([-t,j]+([h] if h else []))
            prev=cur
        self.at=prev
        # The opposite red clique is FULL only in the q=9 branch.
        # For q>=8, two vertices red to all Q must be blue to each
        # other, since adjoining them to eight common gives a red K10.
        seen = {}
        for x in D:
            xs=[]
            for y in D:
                if x==y: continue
                t=new(); xs.append(t)
                add([-t,com[y]]); add([-t,E[x][y]])
                add([-com[y],-E[x][y],t])
            h=seen[x]=new()
            add([-h,*xs])
            for t in xs: add([-t,h])
            add([-prev[9],com[x],h])
        for x,y in combinations(D,2):
            add([-prev[8],com[x],com[y],seen[x],seen[y],E[x][y]])
        # Exact avoidance of C5 using a cyclic cut at a; exact red
        # constraints below use the original 0..39 linear order.
        seq=[a]+D+[b]+K
        W={(x,y):new() for x,y in combinations(seq,2)}
        for x,h,y in combinations(seq,3):
            add([-E[x][h],-E[h][y],W[x,y]])
            add([-W[x,h],-W[h,y],-E[x][y]])
        L,H={},{}
        for width in range(1,40):
            for i in range(40-width):
                j=i+width
                for d,opp,left in ((L,H,True),(H,L,False)):
                    old=(i,j-1) if left else (i+1,j)
                    flip=(i+1,j) if left else (i,j-1)
                    for k in range(2,min(10,width+1)+1):
                        rhs=[] if k==10 else [new()]
                        if rhs: d[i,j,k]=rhs[0]
                        if (*old,k) in d: add([-d[*old,k],*rhs])
                        if k==2: add([E[i][j],*rhs])
                        elif (*flip,k-1) in opp:
                            add([E[i][j],-opp[*flip,k-1],*rhs])

    def query(self,q,budget):
        self.s.conf_budget(budget)
        ans=self.s.solve_limited(assumptions=[self.at[q],-self.at[q+1]])
        if ans is True:
            B=np.zeros((40,40),bool)
            for z in self.s.get_model():
                if 1<=z<=780:
                    i,j=edges[z-1]; B[i,j]=B[j,i]=True
            cnt=certificate(B)
            assert cnt==(0,0,0)
            print("WITNESS",self.key,q,"symmetric blue row masks",
                  [sum(1<<j for j in V if B[i,j]) for i in V],
                  "certificate",cnt,flush=True)
        return ans

# Both possibilities for the packed arc, including wrapped K's; retain
# all absolute linear cuts up to reflection only. Hold one solver at a
# time, and share learned clauses across q. Prior timeouts are not UNSAT.
known=old|packed18|analytic
layouts=[]
for u,v in edges:
    if (u,v)>(39-v,39-u): continue
    for inner,sz in ((True,v-u-1),(False,39-v+u)):
        if sz!=9: continue
        def key(q): return (u,v,9,q) if inner else (u,v,q,9)
        qs=[q for q in (7,1,6,2,5,3,4,8,9) if key(q) not in known]
        if qs: layouts.append((u,v,inner,qs))
# For a wrapped clique the opposite arc is entirely in one linear
# gap, potentially making the 29-vertex source/sink test stronger.
layouts.sort(key=lambda t:(t[2],min(t[0],abs(9-t[0]))))
proved=set()
unknown=Counter()
for u,v,inner,qs in layouts:
    if monotonic()>deadline-3: break
    s=Packed9(u,v,inner)
    solved=[]
    localstop=min(deadline,monotonic()+9)
    for budget in (200,900,2500):
        for q in qs:
            if q in solved or monotonic()>=localstop: continue
            ans=s.query(q,budget)
            if ans is True: raise SystemExit
            if ans is False:
                solved.append(q)
                proved.add((u,v,9,q) if inner else (u,v,q,9))
            else: unknown[budget]+=1
        if len(solved)==len(qs) or monotonic()>=localstop: break
    s.s.delete()
    print("packed 9",(u,v),"inner" if inner else "outer",
          "new UNSAT opposite counts",sorted(solved),"still open",
          sorted(set(qs)-set(solved)),flush=True)
print("new SAT exclusions",len(proved),"limited exits",dict(unknown),
      "all exact branch exclusions so far",len(known|proved),"of",len(allbranches),
      "elapsed",round(monotonic()-start,1),flush=True)
```
