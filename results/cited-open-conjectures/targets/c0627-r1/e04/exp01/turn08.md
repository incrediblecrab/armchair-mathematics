```python
import itertools, math, time, hashlib
from collections import Counter
from functools import lru_cache
import numpy as np
from pysat.solvers import Solver

# Eliminate the five remainder-loss units from the SAT master. A successful
# margin pair must survive every allowed placement of those five units.
# If necessary, partition their placements before learning a blocking clause.
H=np.array([[(i>>k)&1 for k in range(5)] for i in range(32)],dtype=np.int16)
one=[1,2,4,8,16]
ps=list(itertools.permutations(range(5)))
maps=np.array([[sum((m>>p[k]&1)<<k for k in range(5)) for m in range(32)] for p in ps])
w=32**np.arange(5)
def codes(v):return np.sort(maps[:,v],axis=1)@w
def tr(v):return tuple(sum((x>>j&1)<<i for i,x in enumerate(v)) for j in range(5))
def rows(a):return tuple((a>>(5*i))&31 for i in range(5))
rep={}
for v in itertools.combinations_with_replacement(range(32),5):
    if sum(m.bit_count() for m in v)!=17:continue
    a=int(w@v)
    if a!=codes(v).min() or a>codes(tr(v)).min():continue
    orb=set(codes(v))|set(codes(tr(v)))
    rep[a]=sum(120//math.prod(math.factorial(k) for k in Counter(rows(int(b))).values()) for b in orb)
assert len(rep)==128 and sum(rep.values())==1081575

def comp(n,k):
    if k==1:yield (n,);return
    for i in range(n+1):
        for v in comp(n-i,k-1):yield (i,)+v
@lru_cache(None)
def mt(key):
    x,y=key
    v=np.ones(5,dtype=np.int16);v[x]=-1;v[y]=-2
    us=[];ts=[]
    for t in range(16):
        u=t*v%16
        for z in comp((96-int(u.sum()))//16,5):
            us.append(16*np.array(z)+u);ts.append(t)
    U=np.array(us,dtype=np.int16)
    return U,U@H.T,np.array(ts)
def fit(L,keys):
    sides=[]
    for key,v in zip(keys,(L[one,31],L[31,one])):
        u,t,s=mt(key);idx=np.flatnonzero((u<=v).all(1))
        idx=idx[np.argsort(((2*u[idx]-v-1)**2).sum(1),kind="stable")]
        sides.append((u,t,s,idx))
    a,r,ar,ri=sides[0];b,c,ac,ci=sides[1]
    for g,h in ((16,16),(16,8),(8,16),(8,8),(16,1),(1,16),(1,1)):
        cs=ci[ac[ci]%h==0]
        if len(cs):
            vc=c[cs]
            for j in ri[ar[ri]%g==0]:
                hit=np.flatnonzero((vc<=(96+L-r[j,:,None]).min(0)).all(1))
                if len(hit):
                    k=cs[hit[0]]
                    return a[j],b[k],int(ar[j]),int(ac[k])
    return None

class Master:
    def var(self):self.n+=1;return self.n
    def add(self,*l):
        if 1 not in l:self.s.add_clause([a for a in l if a!=-1])
    def lex(self,idx):
        p=1
        for i,j in enumerate(idx):
            if i==j:continue
            for x,y in zip(reversed(self.v[i]),reversed(self.v[j])):
                self.add(-p,x,-y)
                z=self.var()
                self.add(-p,-x,-y,z);self.add(-p,x,y,z)
                p=z
    def __init__(self,a):
        self.n=1;self.s=Solver(name="cadical195");self.s.add_clause([1])
        self.pos=[(i,j) for i in range(5) for j in range(5) if a>>(5*i+j)&1]
        self.full=(1<<17)-1; self.v=[[self.var() for k in range(3)] for e in self.pos]
        for x,y,z in self.v:self.add(-y,x);self.add(-z,y)
        for x,y,z in itertools.combinations(self.v,3):self.add(-x[2],-y[2],-z[2])
        self.cache={}
        self.add(self.ge(self.full,16));self.add(-self.ge(self.full,17))
        for side in range(2):
            v=rows(a) if side==0 else tr(rows(a))
            for i,j in itertools.combinations(range(5),2):
                if v[i]!=v[j]:continue
                sw=lambda k:j if k==i else (i if k==j else k)
                self.lex([self.pos.index((sw(k),l) if side==0 else (k,sw(l))) for k,l in self.pos])
        self.roles=[]
        for i in range(2):
            x=[self.var() for _ in range(5)];y=[self.var() for _ in range(5)]
            for arr in (x,y):
                self.add(*arr)
                for q,r in itertools.combinations(arr,2):self.add(-q,-r)
            for q,r in zip(x,y):self.add(-q,-r)
            self.roles.append((x,y))
        self.inc=np.stack([(H[:,i,None]*H[None,:,j]).ravel() for i,j in self.pos])
        self.masks=(2**np.arange(17))@self.inc
        self.h=self.inc.sum(0).astype(np.int16)
        self.emax=np.minimum(16,np.minimum(3*self.h,2*self.h+2))
        self.bank=set();self.groups=0;self.extra=0;self.maxdepth=0
    def ge(self,m,k):
        if k<=0:return 1
        if k>3*m.bit_count():return -1
        if m&(m-1)==0:return self.v[m.bit_length()-1][k-1]
        key=m,k
        if key in self.cache:return self.cache[key]
        z=self.var();self.cache[key]=z
        f=(m&-m).bit_length()-1;l=m.bit_length()-1
        g=(f^l).bit_length()
        cut=((l>>g)<<g)+(1<<(g-1));a=m&((1<<cut)-1);b=m^a
        na=3*a.bit_count();nb=3*b.bit_count()
        for i in range(max(0,k-nb),min(k,na)+1):self.add(z,-self.ge(a,i),-self.ge(b,k-i))
        for i in range(max(0,k-1-nb),min(k-1,na)+1):self.add(-z,self.ge(a,i+1),self.ge(b,k-i))
        return z
    def lit(self,m,k):
        return self.ge(m,k) if m.bit_count()<=8 else -self.ge(self.full^m,17-k)
    def step(self):
        pos={x for x in self.s.get_model() if x>0}
        E=np.array([sum(q in pos for q in v) for v in self.v],dtype=np.int16)
        assert E.sum()==16 and (E==3).sum()<=2
        keys=tuple(tuple(next(i for i,q in enumerate(v) if q in pos) for v in side) for side in self.roles)
        esc=E@self.inc
        base=15*self.h-4*esc
        guard=set();need={}; leaves=0
        def cover(D,last,left):
            nonlocal leaves
            self.maxdepth=max(self.maxdepth,5-left)
            fixed=D@self.inc
            avail=np.maximum(0,3-D);avail[:last]=0
            dmax=fixed+np.minimum(left,avail@self.inc)
            L=(base-dmax).reshape(32,32)
            pair=fit(L,keys)
            if pair is None:
                if left==0:
                    if np.any((E==3)&(D==3)):
                        # This placement is impossible as long as that cell's
                        # quarter loss remains 3. Guard the learned clause.
                        p=int(np.flatnonzero((E==3)&(D==3))[0])
                        guard.add(-self.v[p][2]);return True
                    M=np.zeros((5,5),dtype=np.int16)
                    for (i,j),e,d in zip(self.pos,E,D):M[i,j]=15-4*e-d
                    order=[[x]+[j for j in range(5) if j not in (x,y)]+[y] for x,y in keys]
                    O=M[np.ix_(*order)]
                    U,T,_=mt((0,4))
                    cuts=np.minimum(U[:,None,:],(H@O)[None,:,:]).sum(2)
                    assert O.sum()==186 and (O>0).sum()==17 and (O//4).sum()==35
                    assert all(np.all((r[None,:]>cuts).any(1)) for r in T)
                    print("CERTIFIED COUNTEREXAMPLE N96=0",O.tolist(),flush=True)
                    return False
                for p in range(last,17):
                    if D[p]==3:continue
                    D[p]+=1
                    ok=cover(D,p,left-1)
                    D[p]-=1
                    if not ok:return False
                return True
            R,C,t,u=pair;leaves+=1
            self.bank.add((tuple(R),tuple(C),t,u,
                           tuple((x if q not in (0,8) else -1,y if q else -1)
                                 for q,(x,y) in zip((t,u),keys))))
            for s,(q,(x,y)) in enumerate(zip((t,u),keys)):
                if q:guard.add(-self.roles[s][1][y])
                if q not in (0,8):guard.add(-self.roles[s][0][x])
            # All completions containing at least one uncovered real M must
            # violate a robust cut in at least one of the covering leaves.
            k=(15*self.h+100-dmax-((H@R)[:,None]+(H@C)[None,:]).ravel())//4
            assert np.all(k>esc)
            for j in np.flatnonzero(k<=self.emax):
                m=int(self.masks[j]);v=int(k[j])
                if v<need.get(m,100):need[m]=v
            return True
        if not cover(np.zeros(17,dtype=np.int16),0,5):return False
        # Drop a disjunct when another necessarily follows from it:
        # E(A)>=k implies E(B)>=k-maximum_loss(A\B).
        kept=[]
        for m,k in sorted(need.items(),key=lambda z:(z[1],-z[0].bit_count())):
            if any(k-v>=min(3*(m&~b).bit_count(),2*(m&~b).bit_count()+2) for b,v in kept):continue
            kept.append((m,k))
        clause=list(guard)+[self.lit(m,k) for m,k in kept]
        assert not any((q>0 and q in pos) or (q<0 and -q not in pos) for q in clause if abs(q)<=max(pos))
        self.add(*clause);self.groups+=1;self.extra+=leaves-1
        return True
    def run(self,secs):
        stop=time.monotonic()+secs
        while time.monotonic()<stop:
            self.s.conf_budget(1800);a=self.s.solve_limited()
            if a is False:return "UNSAT"
            if a is True and not self.step():return "COUNTEREXAMPLE"
        return "UNKNOWN"

previous={16227559,16231655,16233831,16235747,16235815,18333159,18333166,20430055,16236001,17284591}
order=sorted(set(rep)-previous,key=lambda a:(-rep[a],a))
start=time.monotonic();done=[];stats=Counter()
for a in order:
    left=255-(time.monotonic()-start)
    if left<1:break
    m=Master(a);res=m.run(min(12,left));stats[res]+=rep[a]
    if res=="UNSAT":done.append(a)
    print("orbit",a,"weight",rep[a],res,"candidate groups",m.groups,"distinct pairs",len(m.bank),
          "extra placement leaves",m.extra,"max placement depth",m.maxdepth,
          "conflicts",m.s.accum_stats()["conflicts"],"elapsed",round(time.monotonic()-start,1),flush=True)
    m.s.delete()
    if res=="COUNTEREXAMPLE":break
print("new complete orbit codes",done,"labeled counts",dict(stats),
      "cumulative proved",18225+sum(rep[a] for a in done))
```
