```python
import itertools as it
import time
from collections import Counter
from math import comb

from pysat.card import CardEnc, EncType
from pysat.solvers import Cadical153

# An avoider may be made blue-edge-minimal while preserving its marked
# edge and both marked degrees: delete dispensable blue edges not incident
# to the mark. Test criticality with inward AND outward traversal ranks.
# The outward recurrence has its own telescoping budget, also 2(e-190).
start = time.monotonic()

def audit(n, blue):
    L, R, P, Q = {}, {}, {}, {}
    for d in range(n):
        for i in range(n-d):
            j = i+d
            if not d:
                L[i,j] = R[i,j] = 1
                continue
            x, y = R[i,j-1], L[i+1,j]
            L[i,j], R[i,j] = (y,x) if (i,j) in blue else (max(y,x+1),max(x,y+1))
    for d in reversed(range(n)):
        for i in range(n-d):
            j = i+d
            P[i,j] = 1 if j==n-1 else max(P[i,j+1], 1+Q[i,j+1] if (i,j+1) not in blue else 0)
            Q[i,j] = 1 if i==0 else max(Q[i-1,j], 1+P[i-1,j] if (i-1,j) not in blue else 0)
    crit = {e:max(P[e]+L[e[0]+1,e[1]], Q[e]+R[e[0],e[1]-1]) for e in blue}
    return max(L.values()),max(R.values()),crit

class Circuit:
    def var(self):
        self.nv += 1
        return self.nv
    def add(self,*lits):
        if 1 in lits:return
        z=set(lits)-{-1}
        if not any(-a in z for a in z):self.s.add_clause(sorted(z))
    def card(self,lits,bound):
        if len(lits)<=bound:return
        cnf=CardEnc.atmost(lits,bound=bound,top_id=self.nv,encoding=EncType.seqcounter)
        self.nv=max(self.nv,cnf.nv)
        for c in cnf.clauses:self.s.add_clause(c)
    def __init__(self,n,k,S):
        self.n,self.k=n,k
        self.nv=1;self.s=Cadical153();self.s.add_clause([1])
        self.e=e={p:self.var() for p in it.combinations(range(n),2)}
        for i,j,z in it.combinations(range(n),3):self.add(-e[i,j],-e[i,z],-e[j,z])
        rank={}
        def cap(i,j,side):
            if side<2:return min(k,j-i+1)
            a,b=i,n-1-j
            return min(k,1+min(2*a+1,2*b) if side==2 else 1+min(2*b+1,2*a))
        def T(i,j,side,h):
            if h<=1:return 1
            if h>cap(i,j,side):return -1
            key=i,j,side,h
            if key not in rank:rank[key]=self.var()
            return rank[key]
        losses=[[],[]]
        def boundary(i,j,t):
            c=cap(i,j,t)
            for h in range(2,c+1):
                p=T(i,j,t,h)
                if c-h>=S:self.add(p)
                else:losses[t//2].append(-p)
        for i in range(n):
            boundary(0,i,0);boundary(i,n-1,1)
            boundary(i,i,2);boundary(i,i,3)
        mi=sum(min(i,k-1) for i in range(n))
        assert sum(cap(i,i,t)-1 for i in range(n) for t in (2,3))==2*mi
        end=[self.var() for i in range(n)]
        self.card(end,2)
        self.mark={}
        for i,j in e:
            if i+j<=n-1:
                f=self.var();self.mark[i,j]=f
                self.add(-f,e[i,j]);self.add(-f,end[i]);self.add(-f,end[j])
        self.add(*self.mark.values())
        for i in range(n):
            row=[e[min(i,j),max(i,j)] for j in range(n) if j!=i]
            # Thresholds for degree >= k. Upper bound k follows from
            # triangle-freeness and rank avoidance, but propagate it too.
            prev=[]
            for b in row:
                if len(prev)==k:self.add(-prev[-1],-b)
                cur=[]
                for h in range(1,min(k,len(prev)+1)+1):
                    a=prev[h-1] if h<=len(prev) else -1
                    z=prev[h-2] if h>1 else 1
                    p=self.var();cur.append(p)
                    self.add(-a,p);self.add(-b,-z,p)
                    self.add(-p,a,b);self.add(-p,a,z)
                prev=cur
            self.add(-end[i],prev[-1] if len(prev)==k else -1)
        for (i,j),b in e.items():
            for kind,(X,Y,A,B) in enumerate((
                ((i,j-1,1),(i+1,j,0),(i,j,0),(i,j,1)),
                ((i,j,3),(i,j,2),(i,j-1,2),(i+1,j,3))
            )):
                # For red, the two outputs are max(Y,X+1), max(X,Y+1).
                # For blue, the outputs are Y,X. Charge exactly the
                # minimum necessary number of unary excess flags.
                fault=[]
                for u in range(min(S,max(cap(*X),cap(*Y))-2)):
                    f=self.var();losses[kind].append(f)
                    self.add(-f,-b)
                    if fault:self.add(-f,fault[-1])
                    fault.append(f)
                for out,z,carry in ((A,X,Y),(B,Y,X)):
                    for h in range(2,min(k+1,max(cap(*out),cap(*carry),cap(*z)+1))+1):
                        o=T(*out,h);y=T(*carry,h);x=T(*z,h-1)
                        self.add(-y,o);self.add(-b,-o,y)
                        self.add(b,-x,o);self.add(b,-o,x,y)
                        self.add(-o,T(*out,h-1))
                        for u in range(len(fault)+1):
                            self.add(b,-o,T(*z,h-1-u),fault[u] if u<len(fault) else -1)
            # Concatenate at a shared endpoint, counting it once.
            for inner,outer in ((1,2),(0,3)):
                for h in range(2,k+1):
                    self.add(-T(i,j,inner,h),-T(i,j,outer,k+2-h))
            # If blue ij is outside the chosen mark's two stars, turning
            # it red must create a path. Choose which orientation crosses ij.
            direction=self.var()
            for sign,outer,inside in ((direction,2,(i+1,j,0)),(-direction,3,(i,j-1,1))):
                for h in range(2,k+1):
                    self.add(-b,end[i],end[j],sign,T(i,j,outer,h),T(*inside,k+2-h))
        for ls in losses:self.card(ls,S)
        self.groups={}
        for (i,j),f in self.mark.items():self.groups.setdefault(i,[]).append(f)
        self.group={}
        for i,ls in self.groups.items():
            f=self.var();self.group[i]=f
            self.add(-f,*ls)
            for p in ls:self.add(-p,f)
        self.add(*self.group.values())
        self.losses=tuple(map(len,losses))
    def run(self,ass,budget):
        self.s.conf_budget(budget)
        return self.s.solve_limited(assumptions=ass)
    def check(self):
        val=set(self.s.get_model())
        blue={e for e,b in self.e.items() if b in val}
        mark=next(e for e,f in self.mark.items() if f in val)
        l,r,crit=audit(self.n,blue)
        deg=Counter(v for p in blue for v in p)
        assert max(l,r)<=self.k and all(deg[v]==self.k for v in mark)
        assert all(set(mark)&set(e) or c>self.k for e,c in crit.items())
        if self.n!=32:return
        for i,j in it.combinations(range(32),2):
            if (i,j) not in blue and not any(
                tuple(sorted((i,h))) in blue and tuple(sorted((j,h))) in blue
                for h in range(32) if h not in (i,j)):
                blue.add((i,j))
        l,r,_=audit(32,blue)
        deg=Counter(v for p in blue for v in p)
        tris=sum((i,j) in blue and (i,h) in blue and (j,h) in blue
                 for i,j,h in it.combinations(range(32),3))
        mask=sum(1<<j for j,e in enumerate(it.combinations(range(32),2)) if e in blue)
        assert max(l,r)<=13 and tris==0 and all(deg[v]==13 for v in mark)
        print("COUNTEREXAMPLE maximal mask",hex(mask),"blue edges",len(blue),
              "red ranks",l,r,"triangles",tris,"/ 4960","mark",mark,flush=True)

# Check the local criticality test against actually recoloring each edge.
# Also check feasibility with the mark fixed, not merely existentially.
checked=Counter();recolors=0
for n,k in [(4,2),(4,3),(5,2),(5,3),(6,2),(6,3),(6,4)]:
    edges=list(it.combinations(range(n),2))
    need=comb(n,2)-sum(min(i,k-1) for i in range(n))
    possible=set()
    for z in range(need,min(len(edges),need+1)+1):
        for q in it.combinations(edges,z):
            blue=set(q)
            if any((i,j) in blue and (i,h) in blue and (j,h) in blue
                   for i,j,h in it.combinations(range(n),3)):continue
            l,r,crit=audit(n,blue)
            if max(l,r)>k:continue
            for e,h in crit.items():
                assert (h>k)==(max(audit(n,blue-{e})[:2])>k)
                recolors+=1
            deg=Counter(v for p in q for v in p)
            possible.update((i,j) for i,j in q if deg[i]==deg[j]==k)
    m=Circuit(n,k,2)
    for p,f in m.mark.items():
        ok=m.run([f],100000)
        assert ok is (p in possible),(n,k,p,ok)
        if ok:m.check()
        checked[ok]+=1
    m.s.delete()
print("fixed-mark brute-force checks",dict(checked),
      "direct edge recolor comparisons",recolors,flush=True)

m=Circuit(32,13,2)
print("dual circuit: variables",m.nv,"clauses",m.s.nof_clauses(),
      "inward/outward charged literals",m.losses,flush=True)
excluded=set();hit=False
# Include all locations afresh; do not assume earlier UNSAT results.
for budget in (800,4000,16000,60000):
    ct=Counter()
    for i,f in m.group.items():
        pending=[p for p in m.mark if p[0]==i and p not in excluded]
        if not pending or time.monotonic()-start>246 or hit:continue
        z=m.run([f],budget)
        ct["group",z]+=1
        if z is True:m.check();hit=True;break
        if z is False:
            m.add(-f);excluded.update(pending);continue
        for p in pending:
            if time.monotonic()-start>246:break
            ok=m.run([m.mark[p]],max(150,budget//4));ct["pair",ok]+=1
            if ok is True:m.check();hit=True;break
            if ok is False:m.add(-m.mark[p]);excluded.add(p)
    print("budget",budget,"outcomes",sorted((str(k),v) for k,v in ct.items()),
          "excluded",len(excluded),"/",len(m.mark),"elapsed",round(time.monotonic()-start,1),flush=True)
    if hit or len(excluded)==len(m.mark) or time.monotonic()-start>246:break
print("191-edge ceiling excluded pairs",sorted(excluded),"hit",hit,flush=True)
m.s.delete()
```
