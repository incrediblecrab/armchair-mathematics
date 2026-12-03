```python
from itertools import combinations, product
from collections import Counter
from pysat.solvers import Solver
from pysat.card import CardEnc
import time

# Test a necessary subgame before paying for the whole strategy:
# release to D=(v,x,B0), reply at B1 (by relabeling), then every cop
# move in the patch. Display ALL outside neighbors of B1 simultaneously.
# If some slots are unused they can be isolated. No prescribed edges
# between active slots: the solver must realize those edges too.
def run(sig, release, deadline):
    base=4+sum(sig)
    B,J,Y,U=[list(range(4+sum(sig[:k]),4+sum(sig[:k+1]))) for k in range(4)]
    a=B[0]
    D,w=(((0,1,a),B[1]),((0,2,a),J[0]),((1,2,a),Y[0]))[release]
    forced=2+len(U) if release==0 else 2
    n=base+10-forced
    sol=Solver(name="g4")
    sol.add_clause([1])
    top=1
    def var():
        nonlocal top
        top+=1
        return top
    def add(*c):
        if 1 in c:return
        z=set(c)-{-1}
        if not any(-a in z for a in z):sol.add_clause(sorted(z))
    E=[[0]*n for _ in range(n)]
    def fix(i,j,val):
        t=1 if val else -1
        assert E[i][j] in (0,t)
        E[i][j]=E[j][i]=t
    def mv(i,j):return 1 if i==j else E[i][j]
    for i in range(n):fix(i,i,False)
    for i,j in combinations(range(4),2):fix(i,j,(i,j) in ((0,1),(1,2)))
    for p in range(4,base):
        fix(3,p,True)
        fix(0,p,p in Y)
        if p not in Y:fix(1,p,p in J)
        if p in B+U:fix(2,p,p in B)
    for p,q in product(B,U):fix(p,q,True)
    for p in (1,2,a):fix(p,Y[0],False)
    for p in D:fix(p,w,False)
    Z=list(range(base,n))
    for z in Z:fix(3,z,False)
    for p,q in combinations(range(n),2):
        if not E[p][q]:E[p][q]=E[q][p]=var()
    for z in Z:
        for j in range(n):
            if j!=w:add(-E[z][j],E[z][w])
    for z,t in zip(Z,Z[1:]):add(-E[t][w],E[z][w])
    for row in E:
        vs=[e for e in row if e>1]
        cap=10-row.count(1)
        if cap<0:add()
        elif len(vs)>cap:
            cn=CardEnc.atmost(vs,bound=cap,top_id=top)
            top=max(cn.nv,top)
            for c in cn.clauses:sol.add_clause(c)
    # Anchor, reply, and w are fixed under the following transpositions.
    # Put w FIRST in the coordinate order so active slots precede unused
    # ones (sort DESCENDING below). Same order for all transpositions.
    order=[w]+[q for q in range(n) if q!=w]
    for group in (B,J,Y,U,Z):
        H=[p for p in group if p not in (a,Y[0],w)]
        for p,q in zip(H,H[1:]):
            pre=1
            for z in order:
                if z in (p,q) or E[p][z]==E[q][z]:continue
                l,h=E[p][z],E[q][z]
                add(-pre,l,-h)
                t=var()
                add(-pre,l,h,t)
                add(-pre,-l,-h,t)
                pre=t
    cyc=(0,1,2,a,3,Y[0])
    for z in set(range(n))-set(cyc):
        for k in range(6):
            for ones in ({k},{k,(k+1)%6}):
                add(*(-E[z][p] if h in ones else E[z][p] for h,p in enumerate(cyc)))
    def require_all(C,r,targets):
        ZD={}
        for d in product(*(tuple(q for q in range(base) if mv(p,q)!=-1) for p in C)):
            T=tuple(sorted(set(d)))
            if T not in ZD:
                guards=[]
                for q in targets:
                    lits=[mv(r,q)]+[-mv(j,q) for j in T]
                    if -1 in lits:continue
                    if all(l==1 for l in lits):
                        guards=[1];break
                    g=var()
                    for l in lits:add(-g,l)
                    guards.append(g)
                ZD[T]=guards
            add(*(-mv(p,q) for p,q in zip(C,d)),*ZD[T])
    require_all((0,1,2),3,range(3,base))
    require_all(D,w,range(n))
    full=(1<<n)-1
    def p6(A,lim=160):
        out=[]
        def rec(P,end,avail):
            nbr=A[end]&avail
            while nbr:
                t=nbr&-nbr;nbr-=t
                q=t.bit_length()-1
                if len(P)==5:
                    if P[0]<q:
                        out.append(P+(q,))
                        if len(out)==lim:return True
                elif rec(P+(q,),q,avail&~(A[end]|t)):return True
            return False
        for j in range(n):
            if rec((j,),j,full^(1<<j)):break
        return out
    models=cuts=0
    try:
        while time.monotonic()<deadline:
            sol.conf_budget(30000)
            sat=sol.solve_limited()
            if sat is None:continue
            if not sat:return "UNSAT",models,cuts,None
            models+=1
            M={j for j in sol.get_model() if j>0}
            A=[sum(1<<j for j,e in enumerate(row) if e in M) for row in E]
            pp=p6(A)
            if not pp:
                assert max(z.bit_count() for z in A)<=10
                return "SAT",models,cuts,A
            for P in pp:
                cuts+=1
                add(*(-E[p][q] if j==i+1 else E[p][q]
                      for i,p in enumerate(P) for j,q in enumerate(P) if i<j))
        return "UNKNOWN",models,cuts,None
    finally:
        sol.delete()
S=sorted((s for s in product(range(2,7),range(2,7),range(2,7),range(5))
          if sum(s)<=10),key=lambda s:(sum(s),s))
assert len(S)==70
start=time.monotonic()
stats=Counter()
pending=[]
examples={}
for s in S:
    if time.monotonic()-start>228:break
    results=[]
    for release in range(3):
        status,models,cuts,A=run(s,release,min(start+242,time.monotonic()+3))
        results.append(status)
        stats[release,status]+=1
        examples.setdefault((release,status),(s,models,cuts,A))
        if status=="UNSAT":break
    if "UNSAT" not in results:pending.append((s,results))
    if len(pending)<3 or len(pending)%10==0:
        print(s,results,"elapsed",round(time.monotonic()-start,1),flush=True)
print("Tests:",sorted(stats.items()))
print("Not excluded:",pending)
print("First replay witnesses by release/status:",examples)
```
