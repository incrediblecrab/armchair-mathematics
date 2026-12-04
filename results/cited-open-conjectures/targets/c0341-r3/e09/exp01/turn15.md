```python
import itertools as it
import math
import time
from collections import Counter
from fractions import Fraction as Q
import networkx as nx
import numpy as np
from pysat.solvers import Solver
from pysat.card import ITotalizer
from scipy.optimize import linprog

# Price an entire family of dual certificates over the eligible profiles,
# not just the dual found at one profile. Flipping terminal bits by any
# of 4096 masks preserves the minimum over terminal masks. It reverses
# the corresponding S rows and swaps even/odd path multipliers across
# the cut. Optimize the switches AND the profile labels simultaneously.
G=nx.icosahedral_graph()
E=sorted(tuple(sorted(e)) for e in G.edges())
ix={e:i for i,e in enumerate(E)}
def ei(a,b): return ix[tuple(sorted((a,b)))]
def induced(s,path):
    for v in G[path[-1]]:
        if v<=s or v in path or any(v in G[w] for w in path[1:-1]): continue
        q=path+[v]
        if len(q)>=3 and v in G[s]:
            if q[1]<v: yield tuple(ei(a,b) for a,b in zip(q,q[1:]+q[:1]))
        else: yield from induced(s,q)
C=sorted(c for s in range(12) for c in induced(s,[s]))
def patterns(n,t):
    out=set()
    for sep in it.combinations(range(1,t),n-1):
        a=(0,)+sep+(t,); ls=[b-c for b,c in zip(a[1:],a)]
        if max(ls)<=8: out.add(tuple((9-x)//2 if x%2 else x//2 for x in ls))
    return out
bad={n:set().union(*(patterns(n,t) for t in (3,5,7) if t>=n)) for n in set(map(len,C))}
tight={n:patterns(n,9)-bad[n] for n in bad}
def eligible(p):
    return min(p)>=1 and max(p)<=4 and all(tuple(p[i] for i in c) not in bad[len(c)] for c in C)
def midpoint(p):
    mid=[i for i,x in enumerate(p) if x in (2,3)]
    for i,j in it.combinations(mid,2):
        for d in (-1,1):
            q=list(p); q[i]+=1; q[j]+=d
            if eligible(q):
                q[i]-=2; q[j]-=2*d
                if eligible(q): return i,j,d
def var(i,x): return 4*i+x

bits=(np.arange(4096)[None,:]>>np.arange(12)[:,None])&1
S=(1-2*bits).astype(np.int64)
B=np.array([row for u,v in E for row in (bits[u]^bits[v],1-(bits[u]^bits[v]))],dtype=np.int64)
A=np.vstack((S,B))
Sf=S.astype(float); Bf=B.astype(float)
def ints(xx):
    fs=[Q(float(x)).limit_denominator(10**6) for x in xx]
    d=math.lcm(*(x.denominator for x in fs)); v=[int(x*d) for x in fs]
    assert 400000*max([d]+list(map(abs,v)))<2**62
    return d,np.array(v,dtype=np.int64)
def exact(p):
    L=np.array([z for x in p for z in (2*x,9-2*x)])
    r=linprog(-np.ones(4096),A_eq=Sf,b_eq=np.ones(12),A_ub=Bf,b_ub=L,
              bounds=(0,None),method="highs-ds")
    assert r.success
    js=np.flatnonzero(r.x>1e-10); d,v=ints(r.x[js]); e,y=ints(-np.r_[r.eqlin.marginals,r.ineqlin.marginals])
    T=Q(int(v.sum()),d)
    assert min(v)>0 and np.all(S[:,js]@v==d) and np.all(B[:,js]@v<=L*d)
    assert min(y[12:])>=0 and min(y@A)>=e and Q(int(y[:12].sum()+y[12:]@L),e)==T
    return T,(d,list(zip(map(int,js),map(int,v)))),(e,tuple(map(int,y)))

base=[]; nbase=120; why=[[] for i in E]
for i in range(30):
    vs=[var(i,x) for x in range(1,5)]; base.append(vs)
    for a,b in it.combinations(vs,2): base.append([-a,-b])
for c in C:
    for q in sorted(bad[len(c)]): base.append([-var(i,x) for i,x in zip(c,q)])
    for q in sorted(tight[len(c)]):
        mid=[i for i,x in zip(c,q) if x in (2,3)]
        if not mid: continue
        nbase+=1
        for i,x in zip(c,q): base.append([-nbase,var(i,x)])
        for i in mid: why[i].append(nbase)
for i in range(30): base.append([var(i,1),var(i,4)]+why[i])

def switched(y,b):
    v=[z*(-1 if b>>i&1 else 1) for i,z in enumerate(y[:12])]
    for i,(u,w) in enumerate(E):
        pair=y[12+2*i:14+2*i]
        v.extend(reversed(pair) if (b>>u^b>>w)&1 else pair)
    return tuple(v)
class Engine:
    def fresh(self): self.n+=1; return self.n
    def __init__(self,e,y):
        self.e=e; self.y=y; self.s=Solver(name="cadical195",bootstrap_with=base)
        self.n=nbase; self.sw=[self.fresh() for _ in range(12)]
        self.off=-sum(abs(x) for x in y[:12]); costs=[]
        for i,x in enumerate(y[:12]):
            if x: costs.append((self.sw[i] if x<0 else -self.sw[i],2*abs(x)))
        for i,(u,v) in enumerate(E):
            a,b=y[12+2*i:14+2*i]; w=abs(a-b)
            self.off+=9*min(a,b)+w
            if not w: continue
            cut=self.fresh()
            for h,k in it.product((0,1),repeat=2):
                self.s.add_clause([(-self.sw[u] if h else self.sw[u]),(-self.sw[v] if k else self.sw[v]),
                                   (cut if h^k else -cut)])
            ts=[self.fresh() for _ in range(7)]
            for j in range(6): self.s.add_clause([-ts[j+1],ts[j]])
            for x in range(1,5):
                for h in (0,1):
                    L=9-2*x if ((a<b)^bool(h)) else 2*x
                    if L>1: self.s.add_clause([-var(i,x),(-cut if h else cut),ts[L-2]])
            costs.extend((z,w) for z in ts)
        self.div=math.gcd(*(w for z,w in costs))
        penalties=[z for z,w in costs for _ in range(w//self.div)]
        self.cap=min(len(penalties)-1,(9*e-self.off)//self.div)
        self.obj=self.totalizer(penalties,self.cap)
        self.uc=self.totalizer([var(i,4) for i in range(30)],8)
        self.nc=self.totalizer([-var(i,4) for i in range(30)],27)
    def totalizer(self,lits,b):
        with ITotalizer(lits=lits,ubound=b,top_id=self.n) as t:
            self.n=t.top_id
            for cl in t.cnf.clauses: self.s.add_clause(cl)
            return list(t.rhs)
    def at(self,nu,k,budget):
        self.s.conf_budget(budget)
        return self.s.solve_limited(assumptions=[-self.uc[nu],-self.nc[30-nu],-self.obj[k]])
    def model(self):
        m=set(self.s.get_model())
        p=tuple(next(x for x in range(1,5) if var(i,x) in m) for i in range(30))
        b=sum(1<<j for j,z in enumerate(self.sw) if z in m)
        y=switched(self.y,b)
        assert min(np.array(y)@A)>=self.e
        val=sum(y[:12])+sum(y[12+2*i]*2*x+y[13+2*i]*(9-2*x) for i,x in enumerate(p))
        return p,b,val

# Independently turn the 23/10 terminal dual into ordinary nonnegative
# vertex weights and price them by the definition of independence.
p0=tuple(map(int,"332111344344331323434123411142"))
neg={1,2,4,6,8,9,10,11}
nz={23,27,29,33,35,49,51,53,61,64,66,69,71}
y0=tuple(-int(i in neg) if i<12 else 2*int(i in nz) for i in range(72))
assert min(np.array(y0)@A)==6
selected=[(E[(i-12)//2],(2*p0[(i-12)//2],9-2*p0[(i-12)//2])[(i-12)%2]) for i in sorted(nz)]
deg=Counter(v for e,L in selected for v in e)
tw=[(deg[v]-int(v in neg))//2 for v in range(12)]
assert all(2*tw[v]==deg[v]-int(v in neg) and tw[v]>=0 for v in range(12))
def alpha_for(m):
    wt=sum(tw[v] for v in range(12) if m>>v&1)
    for (u,v),L in selected:
        a=(m>>u)&1; b=(m>>v)&1
        if L==1 and a and b: return -1
        wt+=(max(0,L-1-a-b)+1)//2
    return wt
aa=[alpha_for(m) for m in range(4096)]
W=sum(tw)+sum(L-1 for e,L in selected); aa0=max(aa)
print("record ordinary weights: terminals",tw,"unit-weight path interiors (endpoints,length)",selected,
      "W,A",W,aa0,"maximizing terminal mask",aa.index(aa0),"3W-7A",3*W-7*aa0,flush=True)
assert (W,aa0)==(23,10)
ref=tuple(map(int,"123421144244123221424442324443"))
Tref,_,dualref=exact(ref)
assert Tref==Q(15,2)
families=[("23/10",6,y0),("30/13",*dualref)]
t0=time.monotonic(); winner=None
for name,e,y in families:
    H=Engine(e,y)
    print("family",name,"denominator",e,"divisor",H.div,"offset",H.off,flush=True)
    for nu in (8,7,6,5,4,3):
        if time.monotonic()-t0>224: break
        # First exclude any counterexample from this entire switched
        # family; then establish the actual stratum minimum if affordable.
        lb=0; ub=H.cap+1; wit=None; budgeted=[]
        cuts=[(7*e-1-H.off)//H.div,(23*e//3-1-H.off)//H.div]
        while lb<ub and time.monotonic()-t0<227:
            k=cuts.pop(0) if cuts else (lb+ub)//2
            k=max(lb,min(k,ub-1))
            r=H.at(nu,k,5500)
            if r is None:
                budgeted.append(k); break
            if r is False: lb=k+1; continue
            p,b,val=H.model()
            assert p.count(4)==nu and eligible(p) and (val-H.off)%H.div==0
            kreal=(val-H.off)//H.div
            assert lb<=kreal<=k
            ub=kreal; wit=p,b,val
        status=(str(Q(H.off+H.div*lb,e)),str(Q(H.off+H.div*ub,e)) if wit else "no witness")
        if wit:
            p,b,val=wit; T,pr,du=exact(p)
            assert T<=Q(val,e)
            if winner is None or T<winner[0]: winner=T,''.join(map(str,p)),pr,du
            print(name,"units",nu,"switched-bound interval",status,"full LP T",T,
                  "profile",''.join(map(str,p)),"switch",b,"two-edge midpoint",midpoint(p),
                  "budgeted",budgeted,"elapsed",round(time.monotonic()-t0,1),flush=True)
        else:
            print(name,"units",nu,"bound interval",status,"budgeted",budgeted,
                  "elapsed",round(time.monotonic()-t0,1),flush=True)
        if winner and winner[0]<7: break
    H.s.delete()
    if (winner and winner[0]<7) or time.monotonic()-t0>224: break
print("best independently priced witness",winner,flush=True)
```
