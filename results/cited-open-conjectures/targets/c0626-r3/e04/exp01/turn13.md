```python
from itertools import product, permutations, combinations_with_replacement
from functools import lru_cache
import time
import numpy as np
from pysat.card import ITotalizer
from pysat.formula import IDPool
from pysat.solvers import Cadical195

# Test the whole 85-term domain, not just the min-cell-2 slice. Start
# with at most three occupied rows. Then test the 4x5 and 4x6 9-core
# strata: every row and column has >=9 terms. This is a label-independent
# necessary-condition search; failure of this sieve is not N45=0.
def run(a,b,core,budget):
    start=time.monotonic()
    pool=IDPool()
    sat=Cadical195()
    bits=tuple(tuple(pool.id() for _ in range(8)) for _ in range(a*b))
    for bs in bits:
        for u,v in zip(bs,bs[1:]): sat.add_clause([-v,u])
    @lru_cache(None)
    def unary(ls):
        if len(ls)<=1: return ls
        with ITotalizer(lits=ls,ubound=len(ls)-1,top_id=pool.top) as obj:
            pool.top=obj.top_id
            sat.append_formula(obj.cnf.clauses)
            return tuple(obj.rhs)
    allmask=(1<<(a*b))-1
    @lru_cache(None)
    def lits(m,sign):
        return tuple(sign*z for k,bs in enumerate(bits) if m>>k&1 for z in bs)
    def atmost(m,n):
        if n<8*m.bit_count(): sat.add_clause([-unary(lits(m,1))[n]])
    def atleast(m,n):
        if n>0: sat.add_clause([-unary(lits(m,-1))[8*m.bit_count()-n]])
    atmost(allmask,85); atleast(allmask,85)
    masks=lambda n:np.array([[(m>>i)&1 for i in range(n)] for m in range(1,1<<n)],dtype=np.int16)
    M,J=masks(a),masks(b)
    rect=(M[:,None,:,None]*J[None,:,None,:]).reshape(len(M),len(J),a*b)@(1<<np.arange(a*b))
    ri=[int(rect[(1<<i)-1,-1]) for i in range(a)]
    cj=[int(rect[-1,(1<<j)-1]) for j in range(b)]
    for ms in (ri,cj):
        for m,n in zip(ms,ms[1:]):
            p,q=unary(lits(m,-1)),unary(lits(n,1))
            for k in range(len(p)): sat.add_clause([-q[k],-p[-1-k]])
        if core: atleast(ms[-1],9)

    # Every 3x4/4x3 rectangle is <=72 and every 4x4 is <=80
    # in a divisible-margin miss (turns 7 and 10).
    for i,mi in enumerate(M):
        for j,mj in enumerate(J):
            dims=sorted([int(mi.sum()),int(mj.sum())])
            if dims==[3,4]: atmost(int(rect[i,j]),72)
            if dims==[4,4]: atmost(int(rect[i,j]),80)

    # Bounds from all possible sorted totals on each side. Derive
    # rectangle bounds even for cuts not aligned with the sorting.
    def profiles(n,k):
        ps=[p[::-1] for p in combinations_with_replacement(range(9 if core else 0,8*k+1),n)
            if sum(p)==85 and all(not (tuple(sorted((h,k)))==(3,4) and sum(p[-h:])>72)
                                  and not (h==k==4 and sum(p[-h:])>80)
                                  for h in range(1,n+1))]
        return np.array(ps,dtype=np.int16)
    R,C=profiles(a,b),profiles(b,a)
    if not len(R) or not len(C):
        print(a,b,core,"excluded by sorted totals alone",flush=True); sat.delete(); return
    s,t=M.sum(1),J.sum(1)
    def side(p,m,v,k):
        L=np.stack([(np.maximum(0,p-8*(k-j))@m.T).min(0) for j in range(k+1)],1)[:,v]
        U=np.stack([(np.minimum(p,8*j)@m.T).max(0) for j in range(k+1)],1)[:,v]
        return L,U,(p@m.T).min(0)
    l,u,r0=side(R,M,t,b); v,w,c0=side(C,J,s,a)
    lb=np.maximum(np.maximum(l,v.T),r0[:,None]+c0-85); ub=np.minimum(u,w.T)
    for i in range(len(M)):
        for j in range(len(J)):
            if sorted((s[i],t[j]))==[3,4]: ub[i,j]=min(72,ub[i,j])
            if s[i]==t[j]==4: ub[i,j]=min(80,ub[i,j])

    def margins(n,h): return np.array([v for v in product(range(8*h//9+1),repeat=n) if sum(v)==5],dtype=np.int16)*9
    rs,cs=margins(a,b),margins(b,a)
    rr,cc=rs@M.T,cs@J.T
    rmap={tuple(v):i for i,v in enumerate(rs)}; cmap={tuple(v):i for i,v in enumerate(cs)}
    learned=set()
    def block(i,j):
        if (i,j) in learned: return
        learned.add((i,j))
        need=rr[i,:,None]+cc[j]-45
        if (need>ub).any(): return
        clause=[]
        for h,k in zip(*np.where(need>lb)):
            n=int(need[h,k]); m=int(rect[h,k])
            if m.bit_count()*2<=a*b:
                clause.append(-unary(lits(m,1))[n-1])
            else:
                # For total 85, x(m)<n iff deficits outside m are
                # at most 8*|outside| - (86-n).
                z=allmask^m
                bound=8*z.bit_count()-86+n
                if bound>=0: clause.append(-unary(lits(z,-1))[bound])
        sat.add_clause(clause)
    def trace(x,r,c):
        opts=[]
        for k in range(b):
            opts.append([v+(int(c[k])-sum(v),) for v in product(*(range(1+int(x[i,k])) for i in range(a-1)))
                         if 0<=int(c[k])-sum(v)<=x[-1,k]])
        @lru_cache(None)
        def dp(k,rem):
            if k==b: return () if not any(rem) else None
            for v in opts[k]:
                if all(t<=h for t,h in zip(v,rem)):
                    tail=dp(k+1,tuple(h-t for t,h in zip(v,rem)))
                    if tail is not None: return (v,)+tail
            return None
        return dp(0,tuple(map(int,r)))
    proposals=0
    try:
        while time.monotonic()-start<budget:
            sat.conf_budget(6000)
            ans=sat.solve_limited()
            if ans is None: continue
            if not ans:
                print((a,b),"min degree",9 if core else 0,"UNSAT for divisible-margin avoidance;",
                      "proposals",proposals,"learned pairs",len(learned),flush=True)
                return
            model=set(sat.get_model())
            x=np.array([sum(v in model for v in bs) for bs in bits]).reshape(a,b)
            assert x.sum()==85
            cap=M@x
            choices=[]
            for j,c in enumerate(cs):
                lim=np.minimum(cap,c).sum(1)
                for i in np.flatnonzero((rr<=lim).all(1)):
                    n=rr[i,:,None]+cc[j]-45
                    choices.append((int((n>lb).sum()),i,j))
            proposals+=1
            if not choices:
                print((a,b),"min degree",9 if core else 0,"explicit sieve boundary",x.tolist(),
                      "proposals",proposals,"learned pairs",len(learned),flush=True)
                return
            _,i,j=min(choices)
            assert (i,j) not in learned and trace(x,rs[i],cs[j]) is not None
            for p in set(permutations(rs[i])):
                for q in set(permutations(cs[j])): block(rmap[p],cmap[q])
        print((a,b),"min degree",9 if core else 0,"budget; proposals",proposals,
              "learned pairs",len(learned),flush=True)
    finally:
        sat.delete()

run(3,6,False,82)
run(4,5,True,72)
run(4,6,True,85)
```
