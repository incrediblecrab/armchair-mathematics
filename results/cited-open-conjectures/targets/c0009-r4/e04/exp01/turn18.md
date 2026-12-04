```python
from itertools import combinations
from functools import lru_cache
from collections import Counter
from time import monotonic
from pysat.solvers import Cadical195
from pysat.formula import IDPool
from pysat.card import CardEnc, EncType, ITotalizer

start = monotonic()
deadline = start + 252

# Strengthen the forced-pair selection. A qualifying pair is BLUE,
# both degrees are >=25, and its full blue codegree is >=12.
# Work in the actual linear order of the high vertices; no rotations.
#
# First bound the excess weight sum(d-24) of a set X avoiding every
# qualifying pair. Its blue graph is triangle-free by the cap-11
# red-neighborhood union argument. A 26--25 blue edge has zero common
# red neighbors, so its two (independent) neighborhoods partition X:
# |X|<=18. If a 27 is present it is red to all of X and prohibits
# even this 26--25 edge. Two such universally red vertices prohibit
# 25--25 blue edges also (red codegree at most one).
profiles = []
for x in range(41):
    for y in range(41-x):
        for z in range(41-x-y):
            h=x+y+z
            if h>22 or y+z>9: continue
            if z and h>13: continue
            if z and y+z>=2 and h>9: continue
            # If no 26--25 blue edge exists, all 26's are universally
            # red in X. Otherwise X is bipartite and has size <=18.
            if not z and y:
                noedge = h<=14 and (y<2 or h<=9)
                if not noedge and h>18: continue
            profiles.append((x,y,z))
mx=max(x+2*y+3*z for x,y,z in profiles)
print("cap-11-independent excess upper bound",mx,"equality profiles",
      [s for s in profiles if sum((i+1)*v for i,v in enumerate(s))==mx],flush=True)
assert mx==27

# Can a qualifying pair always be selected with a specified rank gap,
# or after trimming high extremes? Keep a MINIMAL subset of high
# vertices of weight >=32. It has 11..32 vertices, total weight 32..34.
# On it, prohibit qualifying pairs only where the selection rule asks
# for one; all other high pairs may still have blue codegree up to 18.
# SAT is only a projection, never a coloring of 40.
class High:
    def __init__(self,n):
        self.n=n; V=range(n); self.s=s=Cadical195(); p=IDPool()
        self.p=p
        E=self.E=[[0]*n for _ in V]
        for i,j in combinations(V,2): E[i][j]=E[j][i]=p.id()
        A=self.A=[p.id() for _ in V]  # 26 or 27
        B=self.B=[p.id() for _ in V]  # 27
        def cl(*xs): s.add_clause(list(xs))
        for a,b in zip(A,B): cl(-b,a)
        def bound(xs,lo,hi):
            if lo>0: s.append_formula(CardEnc.atleast(xs,bound=lo,vpool=p,
                                                       encoding=EncType.seqcounter).clauses)
            if hi<len(xs): s.append_formula(CardEnc.atmost(xs,bound=hi,vpool=p,
                                                           encoding=EncType.seqcounter).clauses)
        bound(A+B,32-n,34-n)
        def rhs(xs,k):
            with ITotalizer(lits=xs,ubound=k,top_id=p.top) as t:
                s.append_formula(t.cnf.clauses); p.top=t.top_id
                return list(t.rhs)
        tot=rhs(A+B,min(len(A+B),34-n))
        for i in V:
            # At total weight 33 no weight-one member; at 34 all
            # weights must be three, or the subset wasn't minimal.
            if 32-n<len(tot): cl(-tot[32-n],A[i])
            if 33-n<len(tot): cl(-tot[33-n],B[i])
            rd=rhs([-E[i][j] for j in V if i!=j],14)
            for k,cond in ((14,[]),(13,[A[i]]),(12,[B[i]])):
                if k<len(rd): cl(*[-v for v in cond],-rd[k])
        F=self.F={}
        for i,j in combinations(V,2):
            f=F[i,j]=p.id()  # IF true then blue codegree <=11 on blue ij.
            red=[]; blue=[]
            inside=[]; outside=[]
            for h in V:
                if h in (i,j): continue
                z=p.id(); cl(E[i][h],E[j][h],z); red.append(z)
                z=p.id(); cl(-E[i][h],-E[j][h],z); blue.append(z)
                (inside if i<h<j else outside).append(z)
            rr=rhs(red,8)
            bb=rhs(blue,min(18,len(blue)))
            # If both arcs contain a common blue neighbor, the previous
            # exhaustive two-arc tests excluded c>=16 for HIGH anchors.
            r=p.id()
            for xs in (inside,outside):
                v=p.id()
                for z in xs: cl(-z,v)
                if xs is inside: vi=v
                else: vo=v
            cl(-vi,-vo,r)
            for cap,conds in ((18,[]),(15,[r]),(11,[f])):
                pre=[-E[i][j]]+[-z for z in conds]
                if cap<len(bb): cl(*pre,-bb[cap])
                for a,da in (([],25),([A[i]],26),([B[i]],27)):
                    for b,db in (([],25),([A[j]],26),([B[j]],27)):
                        k=cap+40-da-db
                        c=pre+[-z for z in a+b]
                        if k<0: cl(*c)
                        elif k<len(rr): cl(*c,-rr[k])
        for i,j,k in combinations(V,3):
            cl(-F[i,j],-F[i,k],-F[j,k],-E[i][j],-E[i][k],-E[j][k])
        W={(i,j):p.id() for i,j in combinations(V,2) if j-i>=2}
        for i,h,j in combinations(V,3):
            cl(-E[i][h],-E[h][j],W[i,j])
            if h-i>=2 and j-h>=2: cl(-W[i,h],-W[h,j],-E[i][j])
        L,R={},{}
        for width in range(1,n):
            for i in range(n-width):
                j=i+width
                for d,o,low in ((L,R,True),(R,L,False)):
                    same=(i,j-1) if low else (i+1,j)
                    flip=(i+1,j) if low else (i,j-1)
                    for k in range(2,min(10,width+1)+1):
                        out=[] if k==10 else [p.id()]
                        if out: d[i,j,k]=out[0]
                        if (*same,k) in d: cl(-d[*same,k],*out)
                        if k==2: cl(E[i][j],*out)
                        elif (*flip,k-1) in o: cl(E[i][j],-o[*flip,k-1],*out)
        self.gates={}

    def query(self,rule,budget):
        s=self.s
        if rule not in self.gates:
            lo,hi,gap=rule
            g=self.gates[rule]=self.p.id()
            for (i,j),f in self.F.items():
                if lo<=i and j<self.n-hi and j-i>=gap: s.add_clause([-g,f])
        s.conf_budget(budget)
        z=s.solve_limited(assumptions=[self.gates[rule]])
        if z:
            m=set(s.get_model())
            return True,tuple(25+(a in m)+(b in m) for a,b in zip(self.A,self.B))
        return z,None

# A monotone selection rule remains true on the original positions:
# embedding the retained subsequence can only increase all three gaps.
rules=[(1,1,1),(0,0,2),(1,0,2),(1,1,2),(0,0,3),(2,0,1),(2,1,1),
       (2,2,1),(0,0,4),(1,1,3)]
ans={r:{} for r in rules}
for n in range(11,33):
    if monotonic()>deadline-3: break
    active=[r for r in rules if True not in ans[r].values()]
    if not active: break
    obj=High(n)
    for r in active:
        if monotonic()>deadline-2: break
        # Apply hereditary implications between rules in the same n.
        if any(ans[q].get(n) is False and all(i>=j for i,j in zip(q,r)) for q in rules):
            ans[r][n]=False; continue
        z,ds=obj.query(r,1600)
        if z is None and monotonic()<deadline-3: z,ds=obj.query(r,6500)
        ans[r][n]=z
        if z: print("projection survives rule",r,"n",n,"degree word",ds,flush=True)
    obj.s.delete()
    print("minimal high subset size",n,"statuses",
          ''.join('U' if ans[r].get(n) is False else 'S' if ans[r].get(n) is True
                  else '?' for r in rules),"elapsed",round(monotonic()-start,1),flush=True)

proven=[r for r in rules if all(ans[r].get(n) is False for n in range(11,33))]
for r in rules:
    print("trim-left,trim-right,min-rank-gap",r,"UNSAT sizes",
          [n for n in range(11,33) if ans[r].get(n) is False],
          "projected SAT sizes",[n for n in range(11,33) if ans[r].get(n) is True],
          flush=True)
print("Exhaustively certified strengthened selection rules:",proven,flush=True)

# Also valid without SAT: any ONE prescribed vertex may be omitted
# (32-3>27), any TWO whose excess sums to <=4, or any collection of
# weight at most four. The arithmetic bound never labels individual
# low-codegree anchor branches UNSAT.
```
