```python
import itertools as it, math, time, signal
from collections import Counter
import numpy as np
from pysat.solvers import Solver

# An adversarial SAT model describes one placement B. For each feasible margin
# pair, add the necessary disjunction of violated flow cuts for a counterexample.
start=time.monotonic()
class Timeout(Exception): pass
def alarm(*_): raise Timeout
signal.signal(signal.SIGALRM,alarm)
def margins(q,full):
    out=[]
    for a in range(q):
        if not full and a not in (0,q//2): continue
        r=[(v*a)%q for v in (-1,1,1,1,-2)]
        n=6-sum(r)//q
        for bars in it.combinations(range(n+4),4):
            t=(-1,)+bars+(n+4,)
            out.append(tuple(x+q*(t[i+1]-t[i]-1) for i,x in enumerate(r)))
    out.sort(key=lambda u:sum(x*x for x in u))
    return np.array(out,dtype=np.int16)
sub=np.array([[(i>>k)&1 for k in range(5)] for i in range(32)],dtype=np.int16)
banks=[margins(8,f)@sub.T for f in (False,True)]

class Engine:
    def __init__(self,s):
        self.edges=[(k//5,k%5) for k in range(25) if s>>k&1]
        self.mask=np.array([[sum(1<<e for e,(r,c) in enumerate(self.edges) if i>>r&1 and j>>c&1)
                             for j in range(32)] for i in range(32)])
        self.V=0
        self.sat=Solver(name="g4")
        self.memo={}
        self.seen=set()
        self.all=(1<<18)-1
        self.var=[[self.new() for k in range(3)] for e in self.edges]
        for x,y,z in self.var:
            self.sat.add_clause([-z,y]);self.sat.add_clause([-y,x])
        self.sat.add_clause([self.ge(self.all,33)])
        self.sat.add_clause([-self.ge(self.all,34)])
        self.tried=self.added=self.nfull=0
    def new(self):
        self.V+=1
        return self.V
    def ge(self,s,k):
        if s.bit_count()==1: return self.var[s.bit_length()-1][k-1]
        key=(s,k)
        if key in self.memo:return self.memo[key]
        p=self.new(); self.memo[key]=p
        # Same fixed decomposition for all thresholds.
        mid=(s.bit_length()+(s&-s).bit_length())//2
        l=s&((1<<mid)-1);r=s^l
        assert l and r
        L,R=3*l.bit_count(),3*r.bit_count()
        for i in range(max(0,k-R),min(k,L)+1):
            j=k-i
            self.sat.add_clause([p]+([-self.ge(l,i)] if i else [])+([-self.ge(r,j)] if j else []))
        for i in range(max(0,k-1-R),min(k-1,L)+1):
            j=k-1-i
            self.sat.add_clause([-p]+([self.ge(l,i+1)] if i<L else [])+([self.ge(r,j+1)] if j<R else []))
        return p
    def witness(self,B,full=False):
        c=np.zeros((5,5),dtype=np.int16)
        for e,p in enumerate(self.edges):c[p]=1+2*B[e]
        cap=sub@c@sub.T
        bank=banks[int(full)]
        rows=bank[(bank<=cap[:,31]).all(axis=1)]
        cols=bank[(bank<=cap[31,:]).all(axis=1)]
        if not len(rows) or not len(cols):return []
        # Favor balanced, near-half margins but diversify the pairs.
        def order(a,u):
            return a[np.argsort(((7*a[:,[1,2,4,8,16]]-4*u)**2).astype(np.int64).sum(axis=1),kind='stable')]
        rows=order(rows,c.sum(axis=1))
        cols=order(cols,c.sum(axis=0))
        got=[]
        for row in rows:
            u=(48-row[:,None]+cap).min(axis=0)
            choices=np.flatnonzero((cols<=u).all(axis=1))
            for ix in choices[:2]:
                got.append((row,cols[ix]))
            if len(got)>=10:break
        return got
    def exclude(self,r,c):
        pair=tuple(r[[1,2,4,8,16]])+tuple(c[[1,2,4,8,16]])
        if pair in self.seen: return
        self.seen.add(pair)
        req=r[:,None]+c[None,:]-48
        active=np.argwhere(req>0)
        cuts={}
        for i,j in active:
            s=int(self.mask[i,j]);n=s.bit_count()
            t=(int(req[i,j])-n+1)//2 # needed B sum >= t
            if t<=max(0,33-3*(18-n)):continue
            assert t<=min(33,3*n)
            cuts[s]=max(cuts.get(s,0),t)
        # Keep only nonredundant lower bounds: one cut dominates another
        # if the difference fits even after charging 3 for each removed cell.
        keys=sorted(cuts,key=lambda s:(-cuts[s],s.bit_count()))
        keep=[]
        for s in keys:
            t=cuts[s]
            if not any(cuts[z]-3*(z&~s).bit_count()>=t for z in keep):
                keep.append(s)
        cl=[]
        for s in keep:
            t=cuts[s]
            if s.bit_count()<=9:cl.append(-self.ge(s,t))
            else:cl.append(self.ge(self.all^s,34-t))
        self.sat.add_clause(cl)
        self.added+=1
    def run(self,secs):
        deadline=time.monotonic()+secs
        first=True
        while time.monotonic()<deadline:
            self.sat.conf_budget(30000)
            sat=self.sat.solve_limited()
            if sat is None:continue
            if not sat:return "PROVED"
            self.tried+=1
            model=set(x for x in self.sat.get_model() if x>0)
            B=[sum(x in model for x in w) for w in self.var]
            assert sum(B)==33
            pairs=self.witness(B)
            if not pairs:
                self.nfull+=1
                pairs=self.witness(B,True)
                if self.nfull<=2:
                    print("half-bank miss",self.edges,B,"full-bank witnesses found (capped)",len(pairs),flush=True)
                if not pairs:return "NO EVEN WITNESS "+str(B)
            for r,c in pairs:self.exclude(r,c)
        return "budget"
for support in (0x1ffff80,0x1fffb21,0x1fffd82,0x1ffff10,0x1fffbc0,0x1fffe0c,0x1ffff04):
    if time.monotonic()-start>228:break
    e=Engine(support);signal.alarm(40)
    try: ans=e.run(32)
    except Timeout:ans="timeout"
    finally:signal.alarm(0)
    print(hex(support),ans,"models",e.tried,"pairs",e.added,"full requests",e.nfull,"vars",e.V,flush=True)
    e.sat.delete()
```
