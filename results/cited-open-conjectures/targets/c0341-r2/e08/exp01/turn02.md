```python
from pathlib import Path
src = r'''
from split_b5_core import *
from pysat.solvers import Solver
from pysat.formula import IDPool
from pysat.card import CardEnc, EncType
from time import monotonic

# Unary threshold signals for additions. Every signal denotes an equivalence,
# including signals appearing negatively in a cut-blocking clause.
class Kernel:
    def __init__(self,k,solver="cadical195",sym=True):
        self.k=k
        self.p=p=k+1
        self.s=Solver(name=solver)
        self.pool=IDPool()
        self.T=self.pool.id()
        self.add([self.T])
        self.var=[[self.pool.id() for j in range(p)] for e in E]
        for x in self.var:
            for a,b0 in zip(x,x[1:]):
                self.add([-b0,a])
        self.cache={}
        self.sums={}
        self.sl=[]
        for a,b0 in zip(A,b):
            terms=tuple((i,1 if t>0 else -1) for i,t in enumerate(a) if t)
            f=sum(s<0 for i,s in terms)
            assert int(b0)==(f-1)//2
            t=p-(f-1)//2
            self.sl.append([self.ge(terms,t+j) for j in (0,2,4)])
            self.add([self.sl[-1][0]])
        for h in heights.T:
            self.add([-self.sl[i][int(t)] for i,t in enumerate(h) if t])
        if sym:
            for g in autos:
                pi=eset(g)
                eq=self.T
                for i,j in enumerate(pi):
                    if i==j: continue
                    # Lex compare serialized order bits of d and pi(d).
                    for a,b0 in zip(self.var[i], self.var[j]):
                        self.add([-eq,-a,b0])
                        n=self.pool.id()
                        self.add([-eq,-a,-b0,n])
                        self.add([-eq,a,b0,n])
                        eq=n
    def add(self,cl):
        if self.T in cl and len(cl)>1: return
        self.s.add_clause(cl)
    def bits(self,terms):
        if terms in self.sums: return self.sums[terms]
        if len(terms)==1:
            i,sgn=terms[0]
            vals=self.var[i] if sgn>0 else [-x for x in self.var[i][::-1]]
        else:
            h=len(terms)//2
            left=self.bits(terms[:h])
            right=self.bits(terms[h:])
            n1,n2=len(left),len(right)
            vals=[self.pool.id() for _ in range(min(n1+n2,self.p+4))]
            for i in range(n1+1):
                for j in range(n2+1):
                    if 0<i+j<=len(vals):
                        self.add(([-left[i-1]] if i else [])+([-right[j-1]] if j else [])+[vals[i+j-1]])
                    if i+j<len(vals):
                        self.add(([left[i]] if i<n1 else [])+([right[j]] if j<n2 else [])+[-vals[i+j]])
        self.sums[terms]=vals
        return vals
    def ge(self,terms,t):
        if t<=0:return self.T
        z=self.bits(terms)
        if t>self.p*len(terms):return -self.T
        assert t<=len(z)
        return z[t-1]
    def label(self):
        pos=set(self.s.get_model())
        return np.array([sum(v in pos for v in x) for x in self.var])
    def check(self,d):
        slack=A@d+b*(2*self.k+3)
        assert slack.min()>=0 and np.all(np.any(slack[:,None]<2*heights,axis=0))
'''
Path("split_b5_sat.py").write_text(src)
exec(src)
for k in (2,3,4,5,8,12,17):
    t=monotonic()
    P=Kernel(k)
    P.s.conf_budget(18000)
    ans=P.s.solve_limited()
    d=P.label() if ans else None
    if ans:P.check(d)
    print("k",k,"SAT",ans,"labels",None if d is None else d.tolist(),"vars",P.s.nof_vars(),
          "conflicts",P.s.accum_stats()["conflicts"],"seconds",round(monotonic()-t,2),flush=True)
    P.s.delete()
```

