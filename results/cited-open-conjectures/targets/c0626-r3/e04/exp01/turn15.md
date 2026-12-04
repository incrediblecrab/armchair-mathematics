```python
from itertools import product, permutations
from functools import lru_cache
import time
import numpy as np
from pysat.card import ITotalizer
from pysat.formula import IDPool
from pysat.solvers import Cadical195

# Fixed-mass decision by monotonicity. For three rows, once column
# margins are fixed, every proper row cut is a singleton or its complement.
# Thus the entire feasible set of row margins is an integer box sliced
# by sum(r)=45. Use this independently of the SAT rectangle encoding.
def run(a,b,L,prior,seconds):
    start=time.monotonic()
    pool=IDPool()
    sat=Cadical195()
    bits=[tuple(pool.id() for _ in range(8)) for _ in range(a*b)]
    for bs in bits:
        for u,v in zip(bs,bs[1:]): sat.add_clause([-v,u])
    full=(1<<(a*b))-1
    @lru_cache(None)
    def unary(mask,sign):
        ls=[sign*z for k,bs in enumerate(bits) if mask>>k&1 for z in bs]
        with ITotalizer(lits=ls,ubound=len(ls)-1,top_id=pool.top) as obj:
            pool.top=obj.top_id
            sat.append_formula(obj.cnf.clauses)
            return tuple(obj.rhs)
    def upper(m,n):
        if n<8*m.bit_count(): sat.add_clause([-unary(m,1)[n]])
    def lower(m,n):
        if n>0: sat.add_clause([-unary(m,-1)[8*m.bit_count()-n]])
    lower(full,L); upper(full,L)
    def masks(n):
        return np.array([[(m>>i)&1 for i in range(n)] for m in range(1,1<<n)],dtype=np.int16)
    M,J=masks(a),masks(b)
    rect=(M[:,None,:,None]*J[None,:,None,:]).reshape(len(M),len(J),a*b)@(1<<np.arange(a*b))
    rows=[int(rect[(1<<i)-1,-1]) for i in range(a)]
    cols=[int(rect[-1,(1<<j)-1]) for j in range(b)]
    for ms in (rows,cols):
        for m,n in zip(ms,ms[1:]):
            p,q=unary(m,-1),unary(n,1)
            for k in range(len(p)): sat.add_clause([-p[-k-1],-q[k]])
    # Because totals are sorted, only the leading rows / columns need
    # these inequalities when the other side is full.
    for (h,k),mx in prior.items():
        if h<=a and k<=b:
            for i,mi in enumerate(M):
                if mi.sum()!=h or (k==b and i!=(1<<h)-2): continue
                for j,mj in enumerate(J):
                    if mj.sum()!=k or (h==a and j!=(1<<k)-2): continue
                    upper(int(rect[i,j]),mx)

    def totals(n,k,row):
        @lru_cache(None)
        def rec(s,h,cap):
            if not h: return [()] if s==0 else []
            return [(v,)+w for v in range((s+h-1)//h,min(s,cap)+1)
                    for w in rec(s-v,h-1,v)]
        ps=[p for p in rec(L,n,8*k) if all(sum(p[:h])<=prior.get((h,k) if row else (k,h),L)
                                             for h in range(1,n+1))]
        return np.array(ps,dtype=np.int16)
    R,C=totals(a,b,True),totals(b,a,False)
    if not len(R) or not len(C):
        sat.delete(); print((a,b,L),"impossible sorted totals",flush=True); return True
    s,t=M.sum(1),J.sum(1)
    def side(P,Q,t,n):
        lo=np.stack([(np.maximum(0,P-8*(n-j))@Q.T).min(0) for j in range(n+1)],1)[:,t]
        hi=np.stack([(np.minimum(P,8*j)@Q.T).max(0) for j in range(n+1)],1)[:,t]
        return lo,hi,(P@Q.T).min(0)
    lr,ur,r0=side(R,M,t,b); lc,uc,c0=side(C,J,s,a)
    lb=np.maximum(np.maximum(lr,lc.T),r0[:,None]+c0-L)
    ub=np.minimum(ur,uc.T)
    for i in range(len(M)):
        for j in range(len(J)): ub[i,j]=min(ub[i,j],prior.get((int(s[i]),int(t[j])),L))
    def margins(n,k): return np.array([v for v in product(range(min(5,8*k//9)+1),repeat=n)
                                        if sum(v)==5],dtype=np.int16)*9
    rs,cs=margins(a,b),margins(b,a)
    rr,cc=rs@M.T,cs@J.T
    rmap={tuple(v):i for i,v in enumerate(rs)}; cmap={tuple(v):i for i,v in enumerate(cs)}
    learned=set()
    def block(i,j):
        if (i,j) in learned: return
        learned.add((i,j))
        need=rr[i,:,None]+cc[j]-45
        if (need>ub).any(): return
        cl=[]
        for h,k in zip(*np.where(need>lb)):
            n=int(need[h,k]); m=int(rect[h,k])
            if 2*m.bit_count()<=a*b:
                cl.append(-unary(m,1)[n-1])
            else:
                z=full^m; bound=8*z.bit_count()-L+n-1
                if bound>=0: cl.append(-unary(z,-1)[bound])
        sat.add_clause(cl)
    def dp(x,r,c):
        opts=[]
        for j in range(b):
            opts.append([v+(int(c[j])-sum(v),) for v in product(*(range(1+int(x[i,j])) for i in range(a-1)))
                         if 0<=int(c[j])-sum(v)<=x[-1,j]])
        @lru_cache(None)
        def rec(j,rem):
            if j==b: return () if not any(rem) else None
            for v in opts[j]:
                if all(t<=h for t,h in zip(v,rem)):
                    tail=rec(j+1,tuple(h-t for h,t in zip(rem,v)))
                    if tail is not None: return (v,)+tail
            return None
        return rec(0,tuple(map(int,r)))
    proposals=0
    try:
        while time.monotonic()-start<seconds:
            sat.conf_budget(5500)
            ans=sat.solve_limited()
            if ans is None: continue
            if not ans:
                print((a,b,L),"UNSAT: all tables at or above mass hit;",
                      "proposals",proposals,"learned pairs",len(learned),flush=True)
                return True
            model=set(sat.get_model())
            x=np.array([sum(v in model for v in bs) for bs in bits]).reshape(a,b)
            assert x.sum()==L
            choices=[]
            cap=M@x
            for j,c in enumerate(cs):
                if (x.sum(0)<c).any(): continue
                good=(rr<=np.minimum(cap,c).sum(1)).all(1)
                if a<=3:
                    upper=np.minimum(x,c).sum(1)
                    lower=np.maximum(0,c-(x.sum(0)-x)).sum(1)
                    assert np.array_equal(good,((lower<=rs)&(rs<=upper)).all(1))
                for i in np.flatnonzero(good):
                    choices.append((int((rr[i,:,None]+cc[j]-45>lb).sum()),i,j))
            proposals+=1
            if not choices:
                print((a,b,L),"divisible-margin miss",x.tolist(),"proposals",proposals,
                      "learned pairs",len(learned),flush=True)
                return False
            _,i,j=min(choices)
            assert (i,j) not in learned and dp(x,rs[i],cs[j]) is not None
            for p in set(permutations(rs[i])):
                for q in set(permutations(cs[j])): block(rmap[p],cmap[q])
        print((a,b,L),"undecided","proposals",proposals,"learned pairs",len(learned),flush=True)
    finally:
        sat.delete()

prior={(4,3):72,(3,4):72,(4,4):80}
for a,b,L,budget in [(2,5,73,18),(2,6,81,18),(3,5,81,47),(3,6,89,80),(4,5,89,77)]:
    status=run(a,b,L,prior,budget)
    if status: prior[a,b]=prior[b,a]=L-1
    elif a==3 and b==5:
        if run(3,5,85,prior,19): prior[3,5]=prior[5,3]=84
print("proved avoiding-mass upper bounds",sorted(prior.items()))
```
