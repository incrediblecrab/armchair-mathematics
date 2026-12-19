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

# One occupied arc with 18 common vertices, but no longer assume that
# it is packed. Delete its h noncommon vertices. A single projected
# UNSAT query then handles every ordering and coloring of those holes.
# In the projection each anchor has 6-h..8 exclusive neighbors, and
# the TWO exclusive counts sum to at least 12-h, not merely 12-2h.
words = []
for ss in combinations(range(18),9):
    if all(x<=2*i for i,x in enumerate(ss)):
        w=np.zeros(18,bool); w[list(ss)]=True
        words.append(w)
words=np.array(words)
assert len(words)==4862

@lru_cache(None)
def good(cut):
    ix=np.r_[np.arange(cut,18),np.arange(cut)]
    out=[]
    for lo in range(0,len(words),256):
        a=words[lo:lo+256]
        b=np.triu(a[:,:,None]&~a[:,None,:],1)
        r=np.triu(~(b|b.transpose(0,2,1))[:,ix][:,:,ix],1)
        L=R=np.broadcast_to(np.triu(np.ones((18,18),bool)),r.shape)
        for k in range(2,11):
            a,b=np.zeros_like(r),np.zeros_like(r)
            a[:,:-1]=R[:,1:]
            b[:,:,1:]=L[:,:,:-1]
            L=np.logical_or.accumulate(r&a,axis=2)
            R=np.logical_or.accumulate((r&b)[:,::-1],axis=1)[:,::-1]
        out.extend((lo+np.flatnonzero(~(L|R).any(axis=(1,2)))).tolist())
    return out

def certificate(B):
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

def compressed(u,v,inner,h):
    n=40-h
    canon=lambda x,y:min((x,y),(n-1-y,n-1-x))
    if inner: return {(h,*canon(u,v-h),True)}
    # Exactly i holes were before u; the rest were after v.
    return {(h,*canon(u-i,v-i),False)
            for i in range(max(0,h-(39-v)),min(h,u)+1)}

class Project:
    def __init__(self,key):
        h,u,v,inner=key
        self.n=n=40-h
        V=list(range(n)); I=V[u+1:v]; O=V[v+1:]+V[:u]
        a,b,C,D=(u,v,I,O) if inner else (v,u,O,I)
        self.C=C
        assert len(C)==18 and len(D)==20-h
        cut=0 if inner else n-v-1
        self.todo=list(good(cut))
        self.gates={}
        self.s=s=Cadical195(); p=self.p=IDPool()
        self.ee=ee=list(combinations(V,2))
        e=self.e=[[0]*n for _ in V]
        for x,y in ee: e[x][y]=e[y][x]=p.id()
        add=s.add_clause
        def bound(xs,lo,hi):
            if lo>0: s.append_formula(CardEnc.atleast(xs,bound=lo,vpool=p,
                                                       encoding=EncType.seqcounter).clauses)
            if hi<len(xs): s.append_formula(CardEnc.atmost(xs,bound=hi,vpool=p,
                                                           encoding=EncType.seqcounter).clauses)
        add([e[a][b]])
        for w in (a,b):
            for x in C: add([e[w][x]])
            bound([e[w][x] for x in D],max(0,6-h),8)
        bound([e[w][x] for w in (a,b) for x in D],max(0,12-h),16)
        for x in D: add([-e[a][x],-e[b][x]])
        for y,z in combinations(D,2):
            add([-e[b][y],-e[y][z]])
            add([-e[z][a],-e[y][z]])
        for w in V:
            if w not in (a,b): bound([e[w][x] for x in V if x!=w],0,27)

        role=self.role={x:p.id() for x in C}
        inc={x:[] for x in C}
        for x,y in combinations(C,2):
            add([-e[x][y],role[x]])
            add([-e[x][y],-role[y]])
            m=p.id(); add([-m,e[x][y]])
            inc[x].append(m); inc[y].append(m)
        for xs in inc.values(): bound(xs,1,1)

        # The matched pair and the anchors form a blue ordered K4.
        # Path levels in each common vertex's neighborhood fix the
        # ranks of a,b, independent of which partner was matched.
        for w in C:
            seq=V[w+1:]+V[:w]
            lab={x:[p.id() for _ in range(3)] for x in seq}
            for x,row in lab.items():
                add([-e[w][x],*row])
                for z in row: add([-z,e[w][x]])
                for i,j in combinations(row,2): add([-i,-j])
            for k in range(3): bound([lab[x][k] for x in seq],0,9)
            add([-role[w],lab[b][1]]); add([-role[w],lab[a][2]])
            add([role[w],lab[b][0]]); add([role[w],lab[a][1]])
            for x,y in combinations(seq,2):
                add([-e[x][y],-lab[x][2],-e[w][y]])
                add([-e[x][y],-e[w][x],-lab[y][0]])
                add([-e[x][y],-lab[x][1],-lab[y][1]])

        W={(i,j):p.id() for i,j in ee if j-i>=2}
        for i,k,j in combinations(V,3):
            add([-e[i][k],-e[k][j],W[i,j]])
            if k-i>=2 and j-k>=2: add([-W[i,k],-W[k,j],-e[i][j]])
        L,R={},{}
        for width in range(1,n):
            for i in range(n-width):
                j=i+width
                for d,o,lo in ((L,R,True),(R,L,False)):
                    old=(i,j-1) if lo else (i+1,j)
                    flip=(i+1,j) if lo else (i,j-1)
                    for k in range(2,min(10,width+1)+1):
                        rhs=[] if k==10 else [p.id()]
                        if rhs: d[i,j,k]=rhs[0]
                        if (*old,k) in d: add([-d[*old,k],*rhs])
                        if k==2: add([e[i][j],*rhs])
                        elif (*flip,k-1) in o: add([e[i][j],-o[*flip,k-1],*rhs])

        # Enumerate leaf and two-exterior clauses once per clique,
        # not once for every Dyck word that contains that clique.
        self.clique_gates={}

    def clique(self,K):
        K=tuple(sorted(K))
        if K in self.clique_gates: return self.clique_gates[K]
        g=self.clique_gates[K]=self.p.id()
        e=self.e; KS=set(K); O=sorted(set(range(self.n))-KS)
        short=set()
        for z in (1,2):
            for kin in combinations(K,10-z):
                for out in combinations(O,z):
                    t=sorted(kin+out)
                    for pat in paths:
                        seq=[t[i] for i in pat]
                        short.add(tuple(sorted(e[x][y] for x,y in zip(seq,seq[1:])
                                               if x not in KS or y not in KS)))
        kept=set()
        for cl in sorted(short,key=lambda c:(len(c),c)):
            if not any(sub in kept for k in range(1,len(cl)) for sub in combinations(cl,k)):
                kept.add(cl); self.s.add_clause([-g,*cl])
        return g

    def query(self,t,budget):
        if t not in self.gates:
            g=self.gates[t]=self.p.id()
            for x,c in zip(self.C,words[t]):
                self.s.add_clause([-g,self.role[x] if c else -self.role[x]])
            for side in (True,False):
                self.s.add_clause([-g,self.clique([x for x,c in zip(self.C,words[t]) if c==side])])
        self.s.conf_budget(budget)
        ans=self.s.solve_limited(assumptions=[self.gates[t]])
        if ans:
            model=set(self.s.get_model())
            B=np.zeros((self.n,self.n),bool)
            for x,y in self.ee: B[x,y]=B[y,x]=self.e[x][y] in model
            assert certificate(B)==(0,0,0)
        return ans

full={}
for u,v in combinations(range(40),2):
    if u+v>39: continue
    for inner,sz in ((True,v-u-1),(False,39-v+u)):
        h=sz-18
        if 1<=h<=3:
            full[u,v,18 if inner else 0,0 if inner else 18]=compressed(u,v,inner,h)
allkeys=set().union(*full.values())
status={}
stats=Counter()
for h in (1,2,3):
    ks=[k for k in allkeys if k[0]==h]
    # Wrapped cores with central absolute cuts were the easiest at 40.
    ks.sort(key=lambda k:(k[3],abs(k[1]-5) if not k[3] else k[1]))
    for key in ks:
        if monotonic()>deadline-3: break
        o=Project(key)
        localstop=min(deadline,monotonic()+max(2.5, (7 if h==1 else 4)))
        orig=len(o.todo); satword=None
        for budget in (250,1000,3500,10000):
            pending=[]
            for j,t in enumerate(o.todo):
                if monotonic()>localstop:
                    pending.extend(o.todo[j:]); break
                ans=o.query(t,budget)
                if ans is True:
                    satword=t; stats['projected SAT']+=1; break
                if ans is None:
                    pending.append(t); stats['limited exits']+=1
                else: stats['UNSAT words']+=1
            o.todo=pending
            if satword is not None or not pending or monotonic()>localstop: break
        status[key]=True if satword is not None else None if o.todo else False
        o.s.delete()
        print("deleted holes / compressed anchors / inner:",key,
              "base words",orig,"projection",status[key],
              "SAT word index",satword,"unresolved if not SAT",
              len(o.todo) if satword is None else "-",flush=True)
    exclusions=[k for k,sub in full.items() if next(iter(sub))[0]==h
                and all(status.get(x) is False for x in sub)]
    compatible=[k for k,sub in full.items() if next(iter(sub))[0]==h
                and any(status.get(x) is True for x in sub)]
    print("holes",h,"full anchor/count branches",sum(next(iter(sub))[0]==h for sub in full.values()),
          "exactly excluded",len(exclusions),sorted(exclusions),
          "having at least one feasible DELETION only",len(compatible),
          "elapsed",round(monotonic()-start,1),flush=True)
    if monotonic()>deadline-3: break
print("projection results",dict(stats),"projected UNSAT/SAT/unknown incl untested",
      dict(Counter(str(status.get(k)) for k in allkeys)),flush=True)
```
