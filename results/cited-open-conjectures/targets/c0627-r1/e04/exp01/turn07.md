```python
import time, itertools, threading, math
from collections import Counter
import numpy as np
from pysat.solvers import Solver

# Exact adversarial master on one support orbit at a time. Use unary
# thresholds for the *loss* from 15 on each occupied cell. The two
# global budgets are only 16 and 5, even though the length is 186.
H=np.array([[(m>>j)&1 for j in range(5)] for m in range(32)],dtype=np.int16)
one=[1,2,4,8,16]
def comp(n,k):
    if k==1:
        yield (n,)
    else:
        for i in range(n+1):
            for a in comp(n-i,k-1): yield (i,)+a
def margins(x,y):
    v=np.ones(5,dtype=np.int16);v[x]=-1;v[y]=-2
    us=[];ts=[]
    for t in range(16):
        a=t*v%16
        for b in comp((96-int(a.sum()))//16,5):
            us.append(a+16*np.array(b));ts.append(t)
    u=np.array(us,dtype=np.int16)
    return u,u@H.T,np.array(ts)
from functools import lru_cache
margins=lru_cache(None)(margins)
def fit(M,keys):
    L=H@M@H.T
    sides=[]
    for key,v in zip(keys,(M.sum(1),M.sum(0))):
        u,t,s=margins(*key)
        idx=np.flatnonzero((u<=v).all(1))
        idx=idx[np.argsort(np.maximum(10*u[idx]-5*v-6,0).sum(1),kind="stable")]
        sides.append((u,t,s,idx))
    a,r,ar,ri=sides[0];b,c,ac,ci=sides[1]
    for g,h in ((16,16),(16,8),(8,16),(8,8),(16,1),(1,16),(1,1)):
        cs=ci[ac[ci]%h==0]
        if not len(cs):continue
        vc=c[cs]
        for j in ri[ar[ri]%g==0]:
            ii=np.flatnonzero(np.all(vc<=(96+L-r[j,:,None]).min(0),axis=1))
            if len(ii):
                k=cs[ii[0]]
                return a[j],b[k],int(ar[j]),int(ac[k])
    return None

class Master:
    def var(self):
        self.n+=1;return self.n
    def add(self,*lits):
        if 1 in lits:return
        self.s.add_clause([a for a in lits if a!=-1])
    def conj(self,a,b):
        if a==1 or b==-1:return b
        if b==1 or a==-1 or a==b:return a
        if a==-b:return -1
        key=tuple(sorted((a,b)))
        if key not in self.ands:
            c=self.var();self.ands[key]=c
            self.add(-c,a);self.add(-c,b);self.add(c,-a,-b)
        return self.ands[key]
    def __init__(self,code):
        self.s=Solver(name="cadical195")
        self.s.add_clause([1]);self.n=1
        self.pos=[(i,j) for i in range(5) for j in range(5) if code>>(5*i+j)&1]
        assert len(self.pos)==17
        self.full=(1<<17)-1;self.ands={};self.cache={}
        self.v=[[[self.var() for u in range(3)] for p in self.pos] for t in range(2)]
        for t in self.v:
            for a,b,c in t:self.add(-c,b);self.add(-b,a)
        for e,d in zip(*self.v):self.add(-e[2],-d[2])
        for a,b,c in itertools.combinations(self.v[0],3):self.add(-a[2],-b[2],-c[2])
        for t,tot in enumerate((16,5)):
            self.add(self.ge(t,self.full,tot))
            self.add(-self.ge(t,self.full,tot+1))
        self.roles=[]
        for _ in range(2):
            x=[self.var() for i in range(5)];y=[self.var() for i in range(5)]
            for side in (x,y):
                self.add(*side)
                for a,b in itertools.combinations(side,2):self.add(-a,-b)
            for a,b in zip(x,y):self.add(-a,-b)
            self.roles.append((x,y))
        self.mask=[sum(1<<p for p,(i,j) in enumerate(self.pos) if a>>i&1 and b>>j&1)
                   for a in range(32) for b in range(32)]
        self.h=np.array([m.bit_count() for m in self.mask],dtype=np.int16)
        self.mx=np.minimum(69,4*np.minimum(16,np.minimum(3*self.h,2*self.h+2))+np.minimum(5,3*self.h))
        self.mx=np.minimum(self.mx,14*self.h)
        self.bank=[];self.uses=Counter()
    def ge(self,t,m,k):
        if k<=0:return 1
        if k>3*m.bit_count():return -1
        if m&(m-1)==0:return self.v[t][m.bit_length()-1][k-1]
        key=(t,m,k)
        if key in self.cache:return self.cache[key]
        z=self.var();self.cache[key]=z
        # A fixed coordinate bisection maximizes sharing between rectangles.
        f=(m&-m).bit_length()-1;l=m.bit_length()-1
        split=((l>>(f^l).bit_length())<<(f^l).bit_length())+(1<<((f^l).bit_length()-1))
        a=m&((1<<split)-1);b=m^a
        assert a and b
        na=3*a.bit_count();nb=3*b.bit_count()
        for i in range(max(0,k-nb),min(k,na)+1):
            self.add(z,-self.ge(t,a,i),-self.ge(t,b,k-i))
        for i in range(max(0,k-1-nb),min(k-1,na)+1):
            self.add(-z,self.ge(t,a,i+1),self.ge(t,b,k-i))
        return z
    def budget(self,t,m,k):
        tot=(16,5)[t]
        if k<=0:return 1
        if k>tot:return -1
        if m.bit_count()>8:
            return -self.ge(t,m^self.full,tot-k+1)
        return self.ge(t,m,k)
    def block(self,R,C,t,u,keys):
        clause=set()
        for side,(scalar,(x,y)) in enumerate(zip((t,u),keys)):
            if scalar:
                clause.add(-self.roles[side][1][y])
                if scalar!=8:clause.add(-self.roles[side][0][x])
        # Failure iff some rectangle loses at least
        # 15h - R(I) - C(J) + 97 of its pristine capacity.
        z=15*self.h+97-((H@R)[:,None]+(H@C)[None,:]).ravel()
        masks={}
        for p in np.flatnonzero(z<=self.mx):
            m=self.mask[p];k=int(z[p])
            if m not in masks or k<masks[m]:masks[m]=k
        for m,k in masks.items():
            assert k>0
            for i in range(max(0,(k-5+3)//4),(k+3)//4+1):
                clause.add(self.conj(self.budget(0,m,i),self.budget(1,m,k-4*i)))
        assert 1 not in clause
        self.add(*clause)
        self.bank.append((tuple(map(int,R)),tuple(map(int,C)),t,u,keys))
        self.uses[t,u]+=1
    def read(self):
        model={a for a in self.s.get_model() if a>0}
        E,D=[np.array([sum(v in model for v in cell) for cell in x],dtype=np.int16) for x in self.v]
        M=np.zeros((5,5),dtype=np.int16)
        for (i,j),e,d in zip(self.pos,E,D):M[i,j]=15-4*e-d
        assert M.sum()==186 and (M>0).sum()==17 and (M//4).sum()==35 and (M>=4).sum()>=15
        keys=tuple(tuple(next(i for i,v in enumerate(side) if v in model) for side in xy) for xy in self.roles)
        return M,keys
    def run(self,sec):
        end=time.monotonic()+sec
        while time.monotonic()<end:
            # Conflict-limited calls; unknown is never treated as UNSAT.
            self.s.conf_budget(3000)
            a=self.s.solve_limited()
            if a is None:continue
            if a is False:return "UNSAT"
            M,keys=self.read()
            f=fit(M,keys)
            if f is None:
                order=[[x]+[j for j in range(5) if j not in (x,y)]+[y] for x,y in keys]
                O=M[np.ix_(*order)]
                U,T,_=margins(0,4)
                cuts=np.minimum(U[:,None,:],(H@O)[None,:,:]).sum(2)
                assert all(np.all((r[None,:]>cuts).any(1)) for r in T)
                print("CERTIFIED N96=0 matrix",O.tolist(),flush=True)
                return "COUNTEREXAMPLE"
            self.block(*f,keys)
        return "UNKNOWN"

# Try previously unclosed orbit representatives first, including large orbits.
codes=[16227559,16231655,16233831,16235747,16235815,18333159,18333166,20430055,
       16236001,17284591]
start=time.monotonic();total=Counter()
for code in codes:
    m=Master(code)
    res=m.run(min(28,253-(time.monotonic()-start)))
    rows=[(code>>(5*i))&31 for i in range(5)]
    def tr(v):return tuple(sum((x>>j&1)<<i for i,x in enumerate(v)) for j in range(5))
    orb=set()
    for v in (rows,tr(rows)):
        for p in itertools.permutations(range(5)):
            orb.add(tuple(sorted(sum((x>>p[k]&1)<<k for k in range(5)) for x in v)))
    wt=sum(120//math.prod(math.factorial(k) for k in Counter(v).values()) for v in orb)
    total[res]+=wt
    print("orbit",code,"row masks",rows,"weight",wt,res,"pairs",len(m.bank),"scalars",sorted(m.uses.items()),
          "vars",m.n,"conflicts",m.s.accum_stats()["conflicts"],"seconds",round(time.monotonic()-start,1),flush=True)
    m.s.delete()
    if res=="COUNTEREXAMPLE" or time.monotonic()-start>250:break
print("labeled support counts",dict(total))
```
