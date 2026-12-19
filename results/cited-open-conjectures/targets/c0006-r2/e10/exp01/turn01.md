```python
from pathlib import Path
import tempfile, sys, time
work = Path(tempfile.mkdtemp(prefix="normalized-mc4-ap9-"))
print("Workspace:", work, flush=True)
src = r'''
from itertools import combinations
from functools import lru_cache
from pysat.card import CardEnc, EncType
from pysat.solvers import Solver

class Instance:
    def __init__(self,n,q,extra=True):
        self.n,self.q=n,q
        V=range(1,n+1); C=range(3,n); S=range(3,n+1)
        self.e=e={ab:i for i,ab in enumerate(combinations(V,2),1)}
        self.top=len(e)+1; T=self.top
        self.cl=[[T]]; self.T=T
        def add(*ls):
            if T in ls or any(-x in ls for x in ls): return
            self.cl.append(list(dict.fromkeys(x for x in ls if x!=-T)))
        self.add=add
        def fresh():
            self.top+=1
            return self.top
        def either_and(a,b,c):
            # a OR (b AND c)
            if a==T: return T
            if -T in (b,c) or b==-c: return a
            if b==T: b,c=c,b
            if c==T or b==c:
                if a==-T or a==b: return b
                if b==-T: return a
                if a==-b: return T
            x=fresh()
            add(-a,x); add(-b,-c,x); add(-x,a,b); add(-x,a,c)
            return x
        @lru_cache(None)
        def dp(left,m,i,j):
            # A path starting at the specified extreme, inside [i,j].
            if j-i+1<m: return -T
            if m==1: return T
            a=dp(left,m,i,j-1) if left else dp(left,m,i+1,j)
            c=dp(False,m-1,i+1,j) if left else dp(True,m-1,i,j-1)
            return either_and(a,-e[i,j],c)
        add(-e[1,2])
        for i in range(1,q): add(e[i,n])
        add(-e[q,n])
        for i in C:
            if i>q:
                s=dp(True,7,i,n-1)
                add(-e[i,n],s); add(e[i,n],-s)
        for i in S: add(-dp(True,9,i,n))
        for a,b,c,d in combinations(V,4):
            if a==1 and b==2: continue
            add(-e[a,b],-e[b,c],-e[c,d],-e[a,d])
        self.hit={}; self.before={}
        seen=-T; hs=[]
        for j in S:
            h8=dp(False,8,3,j); h6=dp(False,6,3,j)
            if h6!=-T: hs.append(h6)
            add(-h8,e[1,j]); add(-h8,e[2,j])
            add(-seen,e[1,j],e[2,j])
            self.before[j]=seen
            self.hit[j]=either_and(-T,h6,-e[2,j])
            seen=either_and(seen,self.hit[j],T)
        add(seen)
        def card(lits,bound,atmost):
            if atmost and bound>=len(lits) or not atmost and bound<=0: return
            enc=(CardEnc.atmost if atmost else CardEnc.atleast)(
                lits=lits,bound=bound,top_id=self.top,encoding=EncType.seqcounter)
            self.top=max(self.top,enc.nv); self.cl.extend(enc.clauses)
        if extra:
            card(hs,n-2-17,False)
            # In cyclic order after v, no red a-b-c has both a,c red to v.
            # Mark b as a sink if a is a red neighbour of v and ab is red.
            for v in (n,1,2):
                U=list(range(v+1,n+1))+list(range(1,v))
                edge=lambda x,y:e[min(x,y),max(x,y)]
                sink={x:fresh() for x in U}
                for a,b in combinations(U,2):
                    add(-edge(v,a),-edge(a,b),sink[b])
                    add(-edge(v,b),-edge(a,b),-sink[a])
                for sign in (-1,1):
                    lits=[either_and(-T,edge(v,x),sign*sink[x]) for x in U]
                    card(lits,8,True)
        dp.cache_clear()
    def p_units(self,p):
        if p is None: return []
        return [self.hit[p],-self.before[p]]
    def rows(self,model):
        pos=set(x for x in model if x>0)
        return [sum(1<<(j-i-1) for j in range(i+1,self.n+1) if self.e[i,j] in pos)
                for i in range(1,self.n+1)]

def certificate(rows):
    n=len(rows)
    def red(i,j): return (rows[i-1]>>(j-i-1))&1
    V=range(1,n+1)
    mc=sum(red(a,b) and red(b,c) and red(c,d) and red(a,d) for a,b,c,d in combinations(V,4))
    ap=sum(not (red(a,i) or red(b,i) or red(b,h) or red(c,h) or red(c,g)
                or red(d,g) or red(d,f) or red(e,f))
           for a,b,c,d,e,f,g,h,i in combinations(V,9))
    return sum(x.bit_count() for x in rows),mc,ap

w27=[int(s,16) for s in "1253f80 1efe000 69efe0 7ffe80 1a7ff8 1fff80 fffc0 34fff 3fec0 1ffe0 fff0 7f00 3fb0 1fc0 fe0 4b0 258 12c 96 4b 0 0 0 0 0 0 0".split()]
def normalized(rows):
    rows=rows[:]; n=len(rows)
    def red(i,j): return (rows[i-1]>>(j-i-1))&1
    q=next(i for i in range(1,n) if not red(i,n))
    for i in range(max(q+1,3),n):
        starts=any(not(red(i,g) or red(b,g) or red(b,f) or red(c,f) or red(c,e) or red(d,e))
                   for b,c,d,e,f,g in combinations(range(i+1,n),6))
        mask=1<<(n-i-1)
        rows[i-1]=(rows[i-1]&~mask)|(mask if starts else 0)
    return rows,q
'''
(work/"search.py").write_text(src)
sys.path.insert(0,str(work))
from search import *
w,q=normalized(w27)
F=Instance(27,q)
units=[v if (w[a-1]>>(b-a-1))&1 else -v for (a,b),v in F.e.items()]
with Solver(name="g4",bootstrap_with=F.cl) as s:
    assert s.solve(assumptions=units)
    model=set(s.get_model())
    p=next(j for j,h in F.hit.items() if h in model)
print("Calibration on normalized [27]: q,p =",q,p,"red,MC4,AP9 =",certificate(w),flush=True)

import threading
def trial(q,p,seconds,budget):
    f=Instance(28,q); start=time.monotonic()
    with Solver(name="g4",bootstrap_with=f.cl) as s:
        s.conf_budget(budget)
        timer=threading.Timer(seconds,s.interrupt); timer.start()
        try: ans=s.solve_limited(assumptions=f.p_units(p),expect_interrupt=True)
        finally: timer.cancel(); timer.join(); s.clear_interrupt()
        print("q,p",q,p, {True:"SAT",False:"UNSAT",None:"UNKNOWN"}[ans],
              "conflicts",s.accum_stats()["conflicts"],"seconds",round(time.monotonic()-start,2),flush=True)
        if ans:
            rows=f.rows(s.get_model())
            print("ROWS"," ".join(format(a,"x") for a in rows),"CERT",certificate(rows),flush=True)
        return ans
for q,p in [(17,None),(17,8),(17,27),(16,None),(15,None),(1,28),(2,28),(1,8),(2,8),(3,8)]:
    if trial(q,p,21,60000): break
```
