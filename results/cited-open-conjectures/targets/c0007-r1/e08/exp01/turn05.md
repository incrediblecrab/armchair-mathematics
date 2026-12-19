```python
from itertools import combinations
from collections import Counter
from time import monotonic
from pysat.card import CardEnc, EncType
from pysat.solvers import Solver

# At budget 90 both peelings fill all slots. If H,T are the two
# zero-based peel ranks of a blue cell, H+T<=3. Each rank r occurs
# 24-r times in EACH peeling, so total slack sum(3-H-T) is only 10.
# Use the actual cell ranks, not merely the number of middle gaps.
def ranks(n,B):
    rem=set(B); H={}
    for r in range(4):
        choose={}
        for i,j in rem:
            key,val=(j,i) if r%2==0 else (i,-j)
            if key not in choose or val<choose[key][0]:
                choose[key]=(val,(i,j))
        layer={p for _,p in choose.values()}
        H.update(dict.fromkeys(layer,r))
        rem-=layer
    if rem:return None
    rem=set(B); T={}
    for r in range(4):
        choose={}
        for i,j in rem:
            key,val=(i,j) if r%2==0 else (j,-i)
            if key not in choose or val<choose[key][0]:
                choose[key]=(val,(i,j))
        layer={p for _,p in choose.values()}
        T.update(dict.fromkeys(layer,r))
        rem-=layer
    assert not rem
    return H,T

def exceptions(n):
    return {(1,2):(0,0),(1,3):(0,1),(2,3):(2,0),(1,4):(0,2),
            (n-1,n):(1,0),(n-2,n):(1,1)}

def direct(n,B):
    return (sum(all(p not in B for p in combinations(q,2))
                for q in combinations(range(1,n+1),5)),
            sum(all(p in B for p in ((a,f),(b,f),(b,e),(c,e),(c,d)))
                for a,b,c,d,e,f in combinations(range(1,n+1),6)))

# Check that the entire slack, including its locations, is as claimed.
# This enumerates edge sets, not models of the encoding used below.
for n in (6,7,8):
    E=list(combinations(range(1,n+1),2))
    hits=0; forced=set(E)
    for missing in combinations(E,len(E)-(4*n-10)):
        B=set(E)-set(missing)
        R=ranks(n,B)
        if R is None:continue
        H,T=R
        exc={p:(H[p],T[p]) for p in B if H[p]+T[p]!=3}
        assert exc==exceptions(n),(n,exc)
        hits+=1;forced&=B
    print("extremal",n,"graphs",hits,"universally blue",sorted(forced),flush=True)

# For general n at zero deficit, the first three and last two exceptional
# cells follow from the mandatory slots A2,C3,M[n-1],D[n-2].
# T=0 is now fully accounted for by all H=3 cells and the three listed
# exceptions of T=0. T=1 is fully accounted for by the remaining H=2
# cells and the two listed T=1 exceptions. Hence exactly one H=0 cell
# must have T=2; it is the column-4 minimum, necessarily row 1 because
# T=2 requires three vertices in (or at the endpoints of) its right gap
# after the row vertex. Its witness forces (2,4) and (2,3).
# All remaining H=0 minima have T=3, and so j-i>=4.

class F:
    def __init__(self,n):
        self.n=n; self.top=1; self.cl=[[1]]
        self.E=list(combinations(range(1,n+1),2))
        self.X={p:self.var() for p in self.E}
        self.h={}; self.t={};self.cache={}
        ex=exceptions(n)
        for i,j in self.E:
            possible=[]
            for h in range(4):
                if h==1 and not 2<=i<=n-1:continue
                if h==2 and not (i>=2 and 3<=j<=n-1):continue
                if h==3 and not (3<=i<=n-2 and j<=n-1):continue
                t=3-h
                if (i,j) in ex:
                    a,t=ex[i,j]
                    if h!=a:continue
                if j-i<t+1:continue
                # T3 needs an earlier column with a strictly larger row
                # and a still earlier column in that larger row.
                v=self.var()
                self.h[i,j,h]=self.t[i,j,t]=v
                possible.append(v)
            g=self.X[i,j]
            self.add(-g,*possible)
            for v in possible:self.add(g,-v)
            for a,b in combinations(possible,2):self.add(-a,-b)
            if (i,j) in ex:self.add(g)
        # Exact peeling via first-of-rank witnesses, including positions
        # without an entry. Each surviving entry of higher rank must have
        # the indicated lower rank STRICTLY before it on this peel line.
        for table,rows_first in ((self.h,False),(self.t,True)):
            for r in range(4):
                row=(r%2==0)==rows_first
                for a in range(1,n+1):
                    line=([(a,j) for j in range(a+1,n+1)] if row else
                          [(i,a) for i in range(1,a)])
                    if (table is self.h and row) or (table is self.t and not row):
                        line.reverse()
                    earlier=-1; avail=[]
                    for i,j in line:
                        for s in range(r+1,4):
                            v=table.get((i,j,s))
                            if v:self.add(-v,earlier)
                        w=table.get((i,j,r))
                        if w:
                            self.add(-w,-earlier)
                            earlier=self.OR(earlier,w);avail.append(w)
                    if table is self.h:
                        needed=(a>=2 if r==0 else 2<=a<=n-1 if r==1 else
                                3<=a<=n-1 if r==2 else 3<=a<=n-2)
                    else:
                        needed=(a<=n-1 if r==0 else a>=3 if r==1 else
                                a<=n-3 if r==2 else a>=5)
                    if needed:self.add(earlier)
                    else:
                        for w in avail:self.add(-w)
        for q in combinations(range(1,n+1),5):
            self.add(*(self.X[p] for p in combinations(q,2)))
        self.inc={i:[self.X[min(i,j),max(i,j)] for j in range(1,n+1) if i!=j]
                  for i in range(1,n+1)}
        # Before column j, previously earned D at i makes i red to
        # everything in (i,j]. Accumulate counts of blocked earlier rows.
        for j in range(2,n+1):
            cut=[1,-1,-1,-1]
            for i in range(1,j):
                z=self.OR(*(self.h[i,k,3] for k in range(j+1,n+1)
                            if (i,k,3) in self.h))
                self.add(-z,-cut[3])
                for s,L in enumerate((18,12,5)):
                    if j-i>L:self.add(-z,-cut[s])
                for s in (1,2,3):
                    if cut[s]==-1:continue
                    for mid in combinations(range(i+1,j),3-s):
                        self.add(-cut[s],*(self.X[p] for p in combinations((i,*mid,j),2)))
                cut=[1]+[self.OR(cut[s],self.AND(cut[s-1],z)) for s in (1,2,3)]
    def var(self):self.top+=1;return self.top
    def add(self,*l):
        s=set(l)
        if 1 in s or any(-i in s for i in s):return
        s.discard(-1);self.cl.append(sorted(s,key=abs))
    def OR(self,*ls):
        a=set(ls);a.discard(-1)
        if 1 in a or any(-i in a for i in a):return 1
        if not a:return -1
        if len(a)==1:return next(iter(a))
        k=tuple(sorted(a))
        if k not in self.cache:
            v=self.cache[k]=self.var()
            self.cl.append([-v,*k])
            self.cl.extend([v,-i] for i in k)
        return self.cache[k]
    def AND(self,*ls):return -self.OR(*(-v for v in ls))
    def card(self,l,k,gate=None):
        if k>=len(l):return
        z=CardEnc.atmost(l,k,top_id=self.top,encoding=EncType.seqcounter)
        self.top=max(self.top,z.nv)
        self.cl.extend(c if gate is None else [-gate,*c] for c in z.clauses)
    def degrees(self,delta):
        n=self.n; excess=2*(4*n-10)-n*delta
        flags=[]
        for i,L in self.inc.items():
            self.card([-v for v in L],len(L)-delta)
            if delta==7:
                self.card(L,delta+excess)
                for k in range(1,excess+1):
                    # degree>=delta+k implies flag; across ALL vertices
                    # there are exactly excess actual threshold crossings.
                    f=self.var();flags.append(f)
                    self.card(L,delta+k-1,-f)
        if flags:self.card(flags,excess)
        if delta==6:
            # At least one degree-six vertex. Partition by its position
            # later; selectors here are implications only.
            self.six=[]
            for i,L in self.inc.items():
                v=self.var();self.six.append(v);self.card(L,6,v)
            self.add(*self.six)

# Validate the complete new dual-rank CNF independently, projected onto
# edge sets. On 8 vertices red K5 cannot be imposed on the direct count
# without checking it, so do that check explicitly for every model.
J=F(8)
count=0
with Solver(name="m22",bootstrap_with=J.cl) as s:
    while s.solve():
        pos=set(s.get_model())
        B={p for p,v in J.X.items() if v in pos}
        assert len(B)==22 and direct(8,B)==(0,0)
        s.add_clause([-J.X[p] for p in B])
        count+=1
# Six absent edges cannot contain all ten edges of a red K5.
assert count==hits,(count,hits)
print("independent dual-rank CNF projection:",count,flush=True)

for delta,seconds in ((7,142),(6,60)):
    I=F(25);I.degrees(delta)
    start=monotonic();ans=None
    with Solver(name='cadical195',bootstrap_with=I.cl) as s:
        while ans is None and monotonic()-start<seconds:
            s.conf_budget(8000);ans=s.solve_limited()
        print("budget 90 minimum degree",delta,
              {True:"SAT",False:"UNSAT (unchecked)",None:"UNKNOWN"}[ans],
              "clauses",len(I.cl),"conflicts",s.accum_stats()["conflicts"],flush=True)
        if ans is True:
            pos=set(s.get_model())
            B={p for p,v in I.X.items() if v in pos}
            result=direct(25,B)
            assert result==(0,0) and len(B)==90
            print("verified red mask",hex(sum(1<<k for k,p in enumerate(I.E) if p not in B)),
                  "hits among 53130 five-sets and 177100 six-sets",result,flush=True)
            break
```
