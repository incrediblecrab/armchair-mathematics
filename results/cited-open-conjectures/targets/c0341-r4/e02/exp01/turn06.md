```python
from collections import Counter
from fractions import Fraction as F
from functools import lru_cache
from math import lcm
from time import monotonic
import numpy as np
from scipy.optimize import linprog, milp, Bounds, LinearConstraint
from scipy.sparse import csr_matrix

start = monotonic()
rng = np.random.default_rng(551306)
E = [(4*i+j,4*i+(j+1)%4) for i in range(3) for j in range(4)]
for i in range(2):
    E += [(4*i+j,4*i+4+j) for j in range(4)]
    E += [(4*i+(j+1)%4,4*i+4+j) for j in range(4)]
E.append((9,11))
base = np.array([1]*4+[11,11,3,3,11,1,11,3,3,2,1,5,9,1,11,7,1,1,11,1,1,1,1,9,1])
lo = 2-base%2
B = (base[4:28]-lo[4:28])//2
U = (11-lo[4:28])//2
def lens(x):
    L=lo.copy()
    L[4:28]+=2*np.array(x)
    return L

adj=[[] for _ in range(12)]
for i,(a,b) in enumerate(E):
    adj[a].append((b,i)); adj[b].append((a,i))
raw={}
def walk(s,u,first,vis,cost,m):
    for v,i in adj[u]:
        d=cost+int(lo[i])
        if d>11: continue
        n=m|((1<<(i-4)) if 4<=i<28 else 0)
        if v==s and first<u and d%2:
            raw[n]=max(raw.get(n,0),(13-d)//2)
        elif v>s and not (vis>>v)&1:
            walk(s,v,v if first<0 else first,vis|1<<v,d,n)
for s in range(12): walk(s,s,-1,1<<s,0,0)
C=[]
for m,r in sorted(raw.items(),key=lambda z:z[0].bit_count()):
    if not any(n&m==n and k>=r for n,k in C): C.append((m,r))
A=np.array([[(m>>j)&1 for j in range(24)] for m,_ in C])
h=np.array([r for _,r in C])
con=LinearConstraint(csr_matrix(A),h,np.inf)
assert len(h)==887 and np.all(A@B>=h)

def exact(vec):
    q=[F(float(v)).limit_denominator(10**6) for v in vec]
    D=lcm(*(v.denominator for v in q))
    return D,np.array([int(D*v) for v in q],dtype=object)

def glued_girth(x,y):
    d=np.full((40,40),9999,dtype=int); np.fill_diagonal(d,0)
    for side,L in enumerate([lens(x),lens(y)]):
        f=lambda v: ((v+side)%4 if v<4 else v+8*side)
        for (u,v),t in zip(E,L):
            for p in (0,1):
                a,b=f(u)+20*p,f(v)+20*(p^(t%2))
                d[a,b]=d[b,a]=t
    for j in range(40): d=np.minimum(d,d[:,j,None]+d[None,j,:])
    return int(np.diag(d[:20,20:]).min())

ids=np.arange(4096)
ids=ids[np.isin(ids%16,[0,1,2,4,8,5,10]) & (((ids>>9)&(ids>>11)&1)==0)]
V=(ids[None,:]>>np.arange(12)[:,None])&1
S=np.array([V[0]*V[2],V[1]*V[3]])
Z=np.array([V[a]*V[b] for a,b in E[4:28]])
o=base[4:28]%2
H=np.column_stack((Z*(2*o-1)[:,None],1-o))
c=np.array([0]*len(ids)+[-1])
M0=np.column_stack((np.vstack((np.ones(len(ids),int),V)),[-2]+[-1]*12))
spH=csr_matrix(H)

class Profiles:
    def __init__(self,d=None):
        # d=None optimizes over the entire diagonal. Fixing d instead gives
        # an attainable symmetric profile with a single value shared by caps.
        self.d=d
        self.M=np.vstack((M0,np.r_[S[0]-S[1],0]))
        self.r=np.array([1]+[0]*13,dtype=int)
        if d is not None:
            self.M=np.vstack((self.M,np.r_[-S[0]*d.denominator,d.denominator]))
            self.r=np.r_[self.r,d.numerator]
        self.spM=csr_matrix(self.M)
        self.cache={}
    def solve(self,x):
        key=tuple(map(int,x))
        if key in self.cache: return self.cache[key]
        b=lens(x)[4:28]//2
        rr=linprog(c,A_eq=self.spM,b_eq=self.r,A_ub=spH,b_ub=b,method='highs-ds')
        assert rr.success,rr.message
        nz=np.flatnonzero(rr.x>0)
        D,w=exact(rr.x[nz])
        assert nz[-1]==len(c)-1 and np.all(w>=0)
        assert np.array_equal(self.M[:,nz]@w,D*self.r) and np.all(H[:,nz]@w<=D*b)
        K=F(int(w[-1]),D)
        d=K-F(int(S[0,nz[:-1]]@w[:-1]),D)
        assert 0<=d<=F(1,2) and (self.d is None or d==self.d)
        T,du=exact([*rr.eqlin.marginals,*rr.ineqlin.marginals])
        v,u=du[:len(self.r)],du[len(self.r):]
        assert np.all(u<=0) and np.all(v@self.M+u@H<=T*c)
        assert F(int(v@self.r+u@b),T)==-K
        self.cache[key]=(K,d,-np.array(u,dtype=float)/T)
        return self.cache[key]

free=Profiles()
control,d0,_=free.solve(B)
assert control==F(31,6)
fixed=Profiles(d0)
best=control
bestfixed=control
pool=[B.copy()]
print("control: diagonal K, seam d =",control,d0,flush=True)
def choose(cost):
    rr=milp(cost,integrality=np.ones(24),bounds=Bounds(np.zeros(24),U),
            constraints=con,options={'mip_rel_gap':0.0,'time_limit':1.5})
    if rr.x is None: return None
    x=np.rint(rr.x).astype(int)
    assert np.all(A@x>=h) and np.all((0<=x)&(x<=U))
    return x

for epoch in range(10000):
    if monotonic()-start>225 or len(free.cache)>=3500: break
    if epoch%3==0:
        x=choose(np.exp(rng.uniform(-2.8,2.8,24)))
        if x is None: continue
    else:
        x=pool[rng.integers(len(pool))].copy()
    mode=free if epoch%2==0 else fixed
    for step in range(5):
        val,d,grad=mode.solve(x)
        fv,fd,_=free.solve(x)
        if fv<best:
            best=fv
            print("new identical-cap minimum: K",fv,"chi_f",2+1/fv,"d",fd,
                  "glued odd girth",glued_girth(x,x),"L",lens(x).tolist(),flush=True)
        if mode is fixed and val<bestfixed:
            bestfixed=val
            print("new fixed-control-profile minimum:",val,"full diagonal optimum",fv,
                  "d",fd,"L",lens(x).tolist(),flush=True)
        if fv<5 and glued_girth(x,x)>=13: break
        if not grad.any(): break
        eta=rng.choice([.001,.012,.08,.42])
        new=choose(grad+eta*np.max(grad)*np.exp(rng.uniform(-2.2,2.2,24)))
        if new is None or np.array_equal(new,x): break
        x=new
    if best<5: break
    if len(pool)<100: pool.append(x.copy())
    elif rng.random()<.3: pool[rng.integers(1,len(pool))]=x.copy()
for label,model in [("entire diagonal",free),("fixed control profile",fixed)]:
    hist=Counter(z[0] for z in model.cache.values())
    print(label,"distinct caps",sum(hist.values()),"smallest exact optima",
          [(str(k),v) for k,v in sorted(hist.items())[:12]])
    if hist:
        xx=min(model.cache,key=lambda x:model.cache[x][0])
        print("minimizer",lens(xx).tolist(),"glued odd girth",glued_girth(xx,xx))
print("elapsed",round(monotonic()-start,1),flush=True)
```
