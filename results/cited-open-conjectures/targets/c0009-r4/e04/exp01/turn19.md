```python
from itertools import combinations
from functools import lru_cache
from collections import Counter
from time import monotonic
import numpy as np
from pysat.solvers import Cadical195
from pysat.card import CardEnc, EncType
from pysat.formula import IDPool

start = monotonic()
deadline = start + 255

# Test the outstanding endpoint-trimming selection rule. If all
# qualifying pairs meet {0,39}, the interior high vertices have excess
# at most 27 (turn 18). Thus the full degree sum is at most 993, hence
# exactly 992 by parity and peeling. The red graph must attain its
# extremal 284 edges. Encode this equality locally, without a global
# 780-input cardinality constraint.
#
# l(i,j),r(i,j) are maximum inward path lengths IN EDGES pinned to i,j
# respectively. Let x=l(i,j-1), y=r(i+1,j). Blue: outputs (x,y).
# Red: outputs (max(x,y+1),max(y,x+1)). Their total increment is
# 2+max(0,abs(x-y)-1). Summing over intervals telescopes to the outer
# boundary. Equality requires saturation everywhere: each red edge
# outputs (y+1,x+1) and neither counter decreases.
def independent(B, a=10, b=5):
    n = len(B)
    @lru_cache(None)
    def f(i,j,low,k):
        if not k: return 1
        if j-i<=k: return 0
        if low:
            return sum(f(i,h,False,k-1) for h in range(i+1,j) if not B[i,h])
        return sum(f(h,j,True,k-1) for h in range(i+1,j) if not B[j,h])
    U = np.triu(B.astype(np.int64),1)
    return tuple(sum(f(i,j,side,a-2) for i,j in combinations(range(n),2)
                     if not B[i,j]) for side in (False,True)) + (
                         int((np.linalg.matrix_power(U,b-1)*U).sum()),)

def tight_scalar(B,r):
    n=len(B); l=np.zeros((n,n),int); h=l.copy()
    ok=True
    for w in range(1,n):
        for i in range(n-w):
            j=i+w; x=l[i,j-1]; y=h[i+1,j]
            if B[i,j]: l[i,j],h[i,j]=x,y
            else:
                l[i,j],h[i,j]=max(x,1+y),max(y,1+x)
                ok &= abs(x-y)<=1
    return (ok and all(l[i,n-1]==min(r,n-1-i) and h[0,i]==min(r,i)
                       for i in range(n))), max(l.max(),h.max())

# Independently check the tight characterization against literal sorted
# subsets on all 32,768 colorings of K6, for two different path lengths.
for a in (4,5):
    n=6; es=list(combinations(range(n),2)); r=a-2
    idx={e:i for i,e in enumerate(es)}
    seq=tuple(i//2 if i%2==0 else a-1-i//2 for i in range(a))
    masks=[]
    for t in combinations(range(n),a):
        for pat in (seq,tuple(a-1-i for i in seq)):
            p=[t[h] for h in pat]
            masks.append(sum(1<<idx[tuple(sorted(e))] for e in zip(p,p[1:])))
    target=sum(n-j for j in range(1,r+1))
    hits=0
    for red in range(1<<len(es)):
        B=np.ones((n,n),bool)
        for k,(i,j) in enumerate(es):
            if red>>k&1: B[i,j]=B[j,i]=False
        t,m=tight_scalar(B,r)
        expected=red.bit_count()==target and not any(red&x==x for x in masks)
        assert bool(t)==expected
        hits+=expected
    print("exhaustive tight-interval calibration",n,a,target,hits,flush=True)

# Exact interior degree profiles if no interior high-high blue pair
# has codegree >=12. All 27's see NO other interior high vertex blue.
# A 26--25 blue edge forces every vertex to see at least one endpoint
# blue, so triangle-freeness splits the high subset into two red
# cliques, each of size <=9. Without such an edge the 26's, too,
# are universally red. The following is a necessary profile filter.
profiles=[]
for x in range(39):
    for y in range(39-x):
        for z in range(39-x-y):
            h=x+y+z; weight=x+2*y+3*z
            if weight<26 or h>22 or y+z>9: continue
            if z and (h>13 or y+z>=2 and h>9): continue
            if y and not z and h>18: continue
            for du,dv in combinations((25,26,27,28),2):
                pass
            for du in (26,27):
                for dv in range(du,28):
                    deficit=weight+du+dv-48-32
                    if 0<=deficit<=1:
                        profiles.append((x,y,z,du,dv,deficit))
assert sorted(set(p[:3] for p in profiles))==[(0,0,9),(0,1,8),(8,9,0),(9,9,0),(10,8,0)]
print("interior (#25,#26,#27), endpoint degrees up to reflection, #23:",
      profiles,flush=True)

class Tight:
    def __init__(self,n,r,cycle,degcap=None):
        self.n=n; self.s=s=Cadical195(); self.p=p=IDPool()
        self.T=T=p.id(); s.add_clause([T])
        self.es=es=list(combinations(range(n),2))
        self.e=e={xy:p.id() for xy in es}
        def cl(*xs):
            if T not in xs:
                s.add_clause([z for z in xs if z!=-T])
        self.cl=cl
        L,H={},{}
        def bit(d,i,j,k):
            if k<=0: return T
            if k>min(j-i,r): return -T
            return d[i,j,k]
        for w in range(1,n):
            for i in range(n-w):
                j=i+w; edge=e[i,j]
                for d in (L,H):
                    for k in range(1,min(w,r)+1):
                        d[i,j,k]=p.id()
                        if k>1: cl(-d[i,j,k],d[i,j,k-1])
                for k in range(1,min(w,r+1)+1):
                    for d,opp,left in ((L,H,True),(H,L,False)):
                        si,sj=(i,j-1) if left else (i+1,j)
                        fi,fj=(i+1,j) if left else (i,j-1)
                        out=bit(d,i,j,k)
                        same=bit(d,si,sj,k); flip=bit(opp,fi,fj,k-1)
                        cl(-same,out)
                        cl(-edge,-out,same)
                        cl(edge,-flip,out)
                        cl(edge,-out,flip)
                if j==n-1: cl(bit(L,i,j,min(w,r)))
                if i==0: cl(bit(H,i,j,min(w,r)))
        if cycle:
            W={(i,j):p.id() for i,j in es if j-i>=2}
            for i,k,j in combinations(range(n),3):
                cl(-e[i,k],-e[k,j],W[i,j])
                if k-i>=2 and j-k>=2: cl(-W[i,k],-W[k,j],-e[i,j])
        self.d={}
        if degcap:
            for i in range(n):
                xs=[e[min(i,j),max(i,j)] for j in range(n) if i!=j]
                s.append_formula(CardEnc.atmost(xs,bound=degcap,vpool=p,
                                                encoding=EncType.seqcounter).clauses)
                # Reuse an exact threshold circuit on the SHORT red degree.
                prev={}
                for j,q in enumerate(xs,1):
                    z=-q; cur={}
                    for k in range(1,min(17,j)+1):
                        v=cur[k]=p.id()
                        a=prev.get(k,-T); b=T if k==1 else prev[k-1]
                        cl(-a,v); cl(-b,-z,v); cl(-v,a,b); cl(-v,a,z)
                    prev=cur
                self.d[i]=prev
        self.cores={}
    def board(self):
        m=set(self.s.get_model())
        b=np.zeros((self.n,self.n),bool)
        for (i,j),z in self.e.items(): b[i,j]=b[j,i]=z in m
        return b

    def profile(self,profile):
        x,y,z,du,dv,deficit=profile
        s,p,e,T=self.s,self.p,self.e,self.T
        gate=p.id()
        def cl(*xs): self.cl(-gate,*xs)
        def exact(xs,k):
            for row in CardEnc.equals(xs,bound=k,vpool=p,encoding=EncType.seqcounter).clauses:
                cl(*row)
        def setdeg(i,d):
            rd=39-d
            cl(self.d[i][rd]); cl(-self.d[i][rd+1])
        setdeg(0,du); setdeg(39,dv)
        I=range(1,39)
        for i in I: cl(-self.d[i][17])
        exact([self.d[i][16] for i in I],deficit)
        exact([-self.d[i][15] for i in I],x+y+z)
        exact([-self.d[i][14] for i in I],y+z)
        exact([-self.d[i][13] for i in I],z)
        def edge(i,j): return e[min(i,j),max(i,j)]
        if z:
            # At most one other high besides the universally red 27's.
            for i,j in combinations(I,2):
                cl(self.d[i][15],self.d[j][15],-edge(i,j))
        else:
            # All 26's are mutually red. Every 25 adjacent to one 26
            # sees ALL the 26's, by zero common red codegree. The active
            # 25's form a red clique; at most one inactive 25 fits with
            # the >=8 universally red-to-it 26's (two inactive cannot
            # be blue since their common red codegree would exceed 1).
            # All 25's are active when y=9. When x=10,y=8, exactly one
            # is inactive and red-disjointness makes it blue to all active.
            left={i:p.id() for i in I}; right={i:p.id() for i in I}
            for i in I:
                cl(self.d[i][14],left[i])
                cl(-left[i],-self.d[i][15]); cl(-right[i],-self.d[i][15])
                cl(self.d[i][15],left[i],right[i]); cl(-left[i],-right[i])
            exact(list(left.values()),9)
            for i,j in combinations(I,2):
                v=edge(i,j)
                cl(-left[i],-left[j],-v); cl(-right[i],-right[j],-v)
                cl(-left[i],-right[j],v); cl(-right[i],-left[j],v)
            # Every outside vertex is complete-blue to the 26's or
            # complete-blue to the active 25's. This follows for each
            # opposite pair individually, independently of vertex order.
            for w in range(40):
                side=p.id()
                for i in I:
                    if w==i: continue
                    cl(-side,self.d[i][14],edge(w,i))
                    cl(side,-right[i],edge(w,i))
        return gate

# A target-size SAT model is independently counted before it can be
# called a witness. Smaller equality tests help distinguish difficulty
# from a genuinely incompatible tight constraint.
for n,r in ((12,2),(16,3),(20,4),(24,5),(28,6),(32,7)):
    o=Tight(n,r,True)
    o.s.conf_budget(1800)
    ans=o.s.solve_limited()
    if ans:
        b=o.board()
        assert independent(b,r+2,5)==(0,0,0) and tight_scalar(b,r)[0]
    print("tight + cycle calibration n,r (r=a-2)",n,r,ans,flush=True)
    o.s.delete()

def run(o,ass,stop):
    while monotonic()<stop:
        o.s.conf_budget(600)
        v=o.s.solve_limited(assumptions=ass)
        if v is not None:
            if v:
                B=o.board()
                cnt=independent(B)
                assert cnt==(0,0,0) and tight_scalar(B,8)[0] and B.sum()==992
                print("WITNESS a=10 b=5 n=40 full symmetric blue masks",
                      [sum(1<<j for j in range(40) if B[i,j]) for i in range(40)],
                      "certificate",cnt,flush=True)
                raise SystemExit
            return False
    return None

o=Tight(40,8,True,27)
root=run(o,[],min(deadline,monotonic()+14))
print("N=40 tight density with NO endpoint selection restrictions:",root,flush=True)
results={}
if root is not False:
    gates={pf:o.profile(pf) for pf in profiles}
    # Split on the actual endpoint edge, without assuming its color.
    # Within each query both endpoint degrees are fixed and every
    # interior vertex order allowed by the case is retained.
    for secs in (4,10,22):
        for pf in profiles:
            for color in (1,-1):
                k=pf,color
                if results.get(k) is False or monotonic()>deadline-1: continue
                results[k]=run(o,[gates[pf],color*o.e[0,39]],
                               min(deadline,monotonic()+secs))
        print("budget per open case",secs,"UNSAT/unknown incl untested",
              dict(Counter(str(results.get((pf,c))) for pf in profiles for c in (1,-1))),
              "elapsed",round(monotonic()-start,1),flush=True)
        if all(results.get((pf,c)) is False for pf in profiles for c in (1,-1)): break
    print("endpoint-avoidance obstruction cases individually UNSAT",
          [(pf,'blue' if c==1 else 'red') for (pf,c),v in results.items() if v is False],
          flush=True)
certified=(root is False or all(results.get((pf,c)) is False
                                for pf in profiles for c in (1,-1)))
print("qualifying high-high pair selectable with BOTH endpoints interior:",
      "PROVED" if certified else "NOT SETTLED",
      "; strict improvement to 497 blue edges:",
      "PROVED" if root is False else "NOT SETTLED",flush=True)
o.s.delete()
```
