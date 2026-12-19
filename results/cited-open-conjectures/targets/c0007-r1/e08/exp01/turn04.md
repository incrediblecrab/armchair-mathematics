```python
from itertools import combinations
from collections import Counter
from time import monotonic
from pysat.solvers import Solver
from pysat.card import CardEnc, EncType

# Zero deficit: in each column the head charges, top to bottom, are
# A M* C D* (A M* in the last column, just A in column 2).
# The minimum cannot already be marked, since that loses C. An unmarked
# row after C would become blocked without earning its mandatory D.
# In each row, from right to left, the charges are A* M C* D, omitting
# boundary slots as appropriate. Encode this language directly.
def charge(n,B):
    h={}
    marked=set()
    blocked=set()
    for j in range(n,1,-1):
        S=[i for i in range(1,j) if (i,j) in B]
        if blocked.intersection(S):
            return None
        if not S:
            continue
        old=[i for i in S if i in marked]
        for i in S:
            h[i,j]=(0 if i==S[0] else 1 if i not in marked
                    else 2 if i==old[0] else 3)
        if old:
            blocked.update(i for i in S if i>old[0])
        marked.update(S[1:])
    return h

def direct(n,B):
    return (sum(all(p not in B for p in combinations(q,2))
                for q in combinations(range(1,n+1),5)),
            sum(all(p in B for p in ((a,f),(b,f),(b,e),(c,e),(c,d)))
                for a,b,c,d,e,f in combinations(range(1,n+1),6)))

class Extremal:
    def __init__(self,n,ramsey=True):
        self.n=n
        self.top=0
        self.cnf=[]
        self.edges=list(combinations(range(1,n+1),2))
        self.x={p:self.new() for p in self.edges}
        self.h={}
        for i,j in self.edges:
            possible=[0]
            if i>=2: possible.append(1)
            if i>=2 and 3<=j<=n-1: possible.append(2)
            if i>=3 and j<=n-1: possible.append(3)
            yl=[self.label(i,j,r) for r in possible]
            self.one_or_none(yl)
            self.cnf.extend([self.x[i,j],-y] for y in yl)
            self.cnf.append([-self.x[i,j],*yl])
        for j in range(2,n+1):
            cells=[(i,j) for i in range(1,j)]
            self.sorted_labels(cells)
            self.one(cells,0)
            if 3<=j<=n-1:self.one(cells,2)
        for i in range(1,n):
            cells=[(i,j) for j in range(n,i,-1)]
            self.sorted_labels(cells)
            if i>=2:self.one(cells,1)
            if 3<=i<=n-2:self.one(cells,3)
        if not ramsey:return

        x=self.x
        for q in combinations(range(1,n+1),5):
            self.cnf.append([x[p] for p in combinations(q,2)])
        for i in range(1,n+1):
            self.card([x[min(i,j),max(i,j)] for j in range(1,n+1) if i!=j],
                      n-19,True)

        # blocked[i,j] iff row i's D occurs strictly to the right of j.
        self.block={}
        for i in range(3,n-1):
            rights=[]
            for j in range(n-1,i,-1):
                if rights:
                    self.block[i,j]=self.disj(rights)
                rights.append(self.h[i,j,3])
        for j in range(2,n+1):
            earlier=[]
            for i in range(1,j):
                z=self.block.get((i,j))
                if not z:continue
                for t,L in enumerate((18,12,5)):
                    if j-i>L:
                        for pre in combinations(earlier,t):
                            self.cnf.append([-z,*(-v for v in pre)])
                for pre in combinations(earlier,3):
                    self.cnf.append([-z,*(-v for v in pre)])
                earlier.append(z)
            for i in range(2,j):
                prev=[self.block[a,j] for a in range(3,i) if (a,j) in self.block]
                for t in (1,2,3):
                    if len(prev)<t:continue
                    k=self.threshold(prev,t)
                    for mid in combinations(range(i+1,j),3-t):
                        self.cnf.append([-k,*[x[p] for p in combinations((i,*mid,j),2)]])
        # Every red clique in a prefix bounds the red clique number among
        # columns whose minimum lies beyond that prefix. Share the prefix
        # and suffix indicators instead of repeatedly listing five-sets.
        for t in (5,8,11,13,16,19):
            late={}
            for j in range(t+1,n+1):
                A=[self.h[i,j,0] for i in range(t+1,j)]
                if A:late[j]=self.disj(A)
            for s in (2,3,4):
                pref=self.new()
                for q in combinations(range(1,t+1),s):
                    self.cnf.append([pref,*[x[p] for p in combinations(q,2)]])
                if t>=(6,13,19)[s-2]:self.cnf.append([pref])
                for q in combinations(late,5-s):
                    self.cnf.append([-pref,*[-late[j] for j in q],
                                     *[x[p] for p in combinations(q,2)]])
                self.conditional_atmost(list(late.values()),(12,5,0)[s-2],pref)
    def new(self):
        self.top+=1
        return self.top
    def label(self,i,j,r):
        v=self.new();self.h[i,j,r]=v
        return v
    def one_or_none(self,ls):
        for a,b in combinations(ls,2):self.cnf.append([-a,-b])
    def one(self,cells,r):
        ls=[self.h[i,j,r] for i,j in cells if (i,j,r) in self.h]
        self.cnf.append(ls)
        self.one_or_none(ls)
    def sorted_labels(self,cells):
        for (i,j),(k,l) in combinations(cells,2):
            for r in range(1,4):
                v=self.h.get((i,j,r))
                if not v:continue
                for s in range(r):
                    w=self.h.get((k,l,s))
                    if w:self.cnf.append([-v,-w])
    def disj(self,ls):
        if len(ls)==1:return ls[0]
        v=self.new()
        self.cnf.append([-v,*ls])
        self.cnf.extend([v,-l] for l in ls)
        return v
    def threshold(self,ls,t):
        if t==1:return self.disj(ls)
        v=self.new()
        for ss in combinations(ls,t):self.cnf.append([v,*[-l for l in ss]])
        return v  # only the forward implication is needed
    def card(self,ls,k,atleast=False):
        if atleast and k<=0:return
        f=CardEnc.atleast if atleast else CardEnc.atmost
        z=f(ls,k,top_id=self.top,encoding=EncType.seqcounter)
        self.top=max(self.top,z.nv);self.cnf.extend(z.clauses)
    def conditional_atmost(self,ls,k,v):
        if len(ls)<=k:return
        a=len(self.cnf)
        self.card(ls,k)
        for c in self.cnf[a:]:c.append(-v)

# Enumerate all models of the charge language on seven vertices and
# independently compare with all maximum-size AP6-free edge subsets.
n=7
J=Extremal(n,False)
expected=set()
for absent in combinations(J.edges,len(J.edges)-(4*n-10)):
    B=set(J.edges)-set(absent)
    if direct(n,B)[1]==0:
        expected.add(frozenset(B))
actual=set()
with Solver(name="m22",bootstrap_with=J.cnf) as s:
    while s.solve():
        pos=set(s.get_model())
        B=frozenset(p for p,v in J.x.items() if v in pos)
        assert B not in actual
        H=charge(n,B)
        assert H is not None and all(J.h[i,j,r] in pos for (i,j),r in H.items())
        actual.add(B)
        s.add_clause([-J.x[p] for p in B])
assert actual==expected
print("exact seven-vertex charge-language check:",len(actual),"extremal graphs",flush=True)

I=Extremal(25)
print("budget 90 compressed instance:",I.top,"variables",len(I.cnf),"clauses",flush=True)

# Partition by the first red edge in the first six vertices, ordered by
# column then row. There must be one, or [6] contains a blue AP6.
first=sorted(combinations(range(1,7),2),key=lambda p:(p[1],p[0]))
branches=[(p,[I.x[q] for q in first[:k]]+[-I.x[p]]) for k,p in enumerate(first)]
deadline=monotonic()+253
with Solver(name="cadical195",bootstrap_with=I.cnf) as s:
    live=branches[:]
    while live and monotonic()<deadline:
        again=[]
        for idx,(p,cube) in enumerate(live):
            if monotonic()>=deadline:
                again.extend(live[idx:])
                break
            s.conf_budget(18000)
            res=s.solve_limited(assumptions=cube)
            if res is True:
                pos=set(s.get_model())
                B={p for p,v in I.x.items() if v in pos}
                counts=direct(25,B)
                assert len(B)==90 and counts==(0,0)
                print("budget 90 verified red mask",
                      hex(sum(1<<k for k,p in enumerate(I.edges) if p not in B)),
                      "hits among 53130 five-sets, 177100 six-sets",counts,flush=True)
                raise SystemExit
            if res is False:
                print("budget 90 first-red branch",p,"UNSAT, core",s.get_core(),
                      "(not independently proof-checked)",flush=True)
            else:
                again.append((p,cube))
        live=again
    print("budget 90 unresolved first-red branches:",[p for p,c in live],
          "cumulative conflicts",s.accum_stats()["conflicts"],flush=True)
```
