```python
import itertools as it
import math, time
from collections import Counter
from fractions import Fraction as F

import numpy as np
from scipy.optimize import milp, Bounds, LinearConstraint, linprog
from scipy.sparse import coo_matrix

start = time.monotonic()
pairs = list(it.combinations(range(4),2))
P = list(it.permutations(range(4)))
def orient(w): return w if next(x for x in w if x)>0 else tuple(-x for x in w)
W = [orient(tuple(int(k==i)-int(k==j) for k in range(4))) for i,j in pairs]
W += [tuple(1 if k in (0,j) else -1 for k in range(4)) for j in (1,2,3)]
W += [orient(tuple(3 if k==i else -1 for k in range(4))) for i in range(4)]
tau = [sum(max(0,x) for x in w) for w in W]
Q = [tuple(-w[i]*w[j] for i,j in pairs) for w in W]
def ph(h,p): return tuple(h[pairs.index(tuple(sorted((p[i],p[j]))))] for i,j in pairs)
def cost(h):
    return tuple(F(3*t*t-sum(i*j for i,j in zip(q,h)),2*t**3) for q,t in zip(Q,tau))
graphs=sorted([h for h in it.product(range(2),repeat=6) if h==min(ph(h,p) for p in P)],
              key=lambda h:-sum(h))
def tag(h): return ''.join(map(str,h))

class Instance:
    def __init__(self,N):
        self.N=N
        self.T=(N+2)**2//4
        X=[(x,y-x-1,z-y-1,N+2-z) for x,y,z in it.combinations(range(N+3),3)]
        self.X=X
        lines=[]
        for i,w in enumerate(W):
            groups={}
            for j,x in enumerate(X):
                k=min(a//v for a,v in zip(x,w) if v>0)
                key=tuple(a-k*v for a,v in zip(x,w))
                groups.setdefault(key,[]).append(j)
            lines.extend((i,tuple(js)) for js in groups.values())
        self.lines=lines
        self.good=[]

    def search(self,pr,sec):
        # Minimize over integral cell assignments on a shared shift. Merge
        # coincident singletons and discard every dominated singleton.
        if any(all(a<=b for a,b in zip(p,pr)) for p in self.good):
            return "implied",None,None
        L=math.lcm(*(x.denominator for x in pr))
        large=[]; tiny={}
        for d,js in self.lines:
            q=int(pr[d]*L)
            if len(js)>1:large.append((q,d,js))
            elif js[0] not in tiny or tiny[js[0]][0]>q:tiny[js[0]]=(q,d,js)
        for q,d,js in large:
            for j in js:
                if j in tiny and tiny[j][0]>=q:del tiny[j]
        lines=large+list(tiny.values())
        m,n=len(self.X),len(lines)
        rs=[]; cs=[]
        for i,(_,_,js) in enumerate(lines):
            rs.extend(js);cs.extend([i]*len(js))
        A=coo_matrix((np.ones(len(rs)),(rs,cs)),shape=(m,n)).tocsc()
        prices=np.array([q for q,_,_ in lines],dtype=float)
        lp=linprog(prices,A_ub=-A,b_ub=-np.ones(m),bounds=(0,None),method="highs")
        # A site packing gives a rigorous root bound, despite the LP solver.
        B=10**7
        w=np.maximum(0,np.floor(-lp.ineqlin.marginals*B).astype(np.int64))
        hits=np.rint(A.T@w).astype(np.int64)
        caps=prices.astype(np.int64)*B
        rho=min((F(int(c),int(a)) for a,c in zip(hits,caps) if a>c),default=F(1))
        lo=F(math.ceil(F(int(w.sum()),B)*rho),L)
        if lo>=self.T:
            self.good.append(pr)
            return "exactLP",lo,None
        # Reduced costs prune columns before branch-and-bound at strict cutoff.
        slack=np.array([float(F(c)-F(int(a),B)*rho) for c,a in zip(prices.astype(int),hits)])
        raw=float(F(int(w.sum()),B)*rho)
        keep=np.flatnonzero(raw+slack<=self.T*L-1+1e-6)
        AA=A[:,keep]; cc=prices[keep]
        if (np.asarray(AA.sum(axis=1)).ravel()==0).any():
            self.good.append(pr)
            return "reduced",lo,None
        cons=[LinearConstraint(AA,1,np.inf),LinearConstraint(cc,-np.inf,self.T*L-1)]
        res=milp(cc,integrality=np.ones(len(keep)),bounds=Bounds(0,1),
                 constraints=cons,options={'time_limit':sec,'mip_rel_gap':0})
        if res.status==2:
            self.good.append(pr)
            return "infeasibleMILP",lo,len(keep)
        if res.x is None:return "timeout",lo,len(keep)
        sel=[lines[j] for j,x in zip(keep,res.x) if x>.5]
        assert {k for _,_,js in sel for k in js}==set(range(m))
        areas=[sum(d==i for _,d,_ in sel) for i in range(13)]
        v=sum(q*a for q,a in zip(pr,areas))
        assert v<self.T
        return "cheap-shift",lo,(v,areas)

cache={}
for N in (3,4,5,6,7,8,9,10,11,12,13,14,15):
    if time.monotonic()-start>228:break
    inst=cache[N]=Instance(N)
    types=[("relative",tuple(F(1,t) for t in tau))]
    types += [(tag(h),cost(h)) for h in graphs]
    print("sites",len(inst.X),"N",N,"canonical count",inst.T,flush=True)
    for name,p in types:
        left=267-(time.monotonic()-start)
        if left<3:break
        state,lo,extra=inst.search(p,min(6,left))
        print(" ",name,state,"root",str(lo),"detail",extra,flush=True)
    for n in range(6,N+2,2):
        if all(j in cache and all(any(all(a<=b for a,b in zip(p,cost(h))) for p in cache[j].good)
                                  for h in graphs) for j in (n-1,n-2,n-3)):
            print("ALL-METRIC numerical integer exclusion at lattice n",n,flush=True)
            raise SystemExit
```
