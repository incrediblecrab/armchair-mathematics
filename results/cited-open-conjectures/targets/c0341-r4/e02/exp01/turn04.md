```python
from collections import Counter
from fractions import Fraction as F
from math import lcm
from time import monotonic
import numpy as np
from scipy.optimize import linprog, milp, Bounds, LinearConstraint
from scipy.sparse import csr_matrix

start = monotonic()
rng = np.random.default_rng(41351)
E = [(4*i+j,4*i+(j+1)%4) for i in range(3) for j in range(4)]
for i in range(2):
    E += [(4*i+j,4*i+4+j) for j in range(4)]
    E += [(4*i+(j+1)%4,4*i+4+j) for j in range(4)]
E += [(9,11)]
base = np.array([1]*4+[11,11,3,3,11,1,11,3,3,2,1,5,9,1,11,7,1,1,11,1,1,1,1,9,1])
lo = 2-base%2
B = (base[4:28]-lo[4:28])//2
U = (11-lo[4:28])//2
def lengths(x):
    L = lo.copy()
    L[4:28] += 2*np.array(x)
    return L

# Exact odd-cycle inequalities on the entire same-parity box, not just near BASE.
adj = [[] for _ in range(12)]
for i,(a,b) in enumerate(E):
    adj[a].append((b,i)); adj[b].append((a,i))
raw = {}
def walk(s,u,first,vis,cost,m):
    for v,i in adj[u]:
        d = cost+int(lo[i])
        if d>11: continue
        n = m | ((1<<(i-4)) if 4<=i<28 else 0)
        if v==s and first<u and d%2:
            raw[n] = max(raw.get(n,0),(13-d)//2)
        elif v>s and not (vis>>v)&1:
            walk(s,v,v if first<0 else first,vis|1<<v,d,n)
for s in range(12): walk(s,s,-1,1<<s,0,0)
C = []
for m,r in sorted(raw.items(),key=lambda z:z[0].bit_count()):
    if not any(n&m==n and k>=r for n,k in C): C.append((m,r))
A = np.array([[(m>>j)&1 for j in range(24)] for m,_ in C])
h = np.array([r for _,r in C])
lincon = LinearConstraint(csr_matrix(A),h,np.inf)
assert np.all(A@B>=h)
print("global undominated cycle inequalities:",len(C),Counter(h),flush=True)

def parity_girth(L):
    d=np.full((24,24),9999,dtype=int); np.fill_diagonal(d,0)
    for (a,b),t in zip(E,L):
        for p in (0,1):
            u,v=a+12*p,b+12*(p^(t%2))
            d[u,v]=d[v,u]=t
    for j in range(24): d=np.minimum(d,d[:,j,None]+d[None,j,:])
    return int(np.diag(d[:12,12:]).min())

def rational(vec):
    return [F(float(t)).limit_denominator(10**6) for t in vec]
def integral(vec):
    D=lcm(*(a.denominator for a in vec))
    return D,np.array([int(a*D) for a in vec],dtype=object)

class CapLP:
    # Normalize the EXTRA palette mass to 1. Maximize vertex mass K, so the
    # optimal ratio is 2+1/K. K is concave in the path-length budgets. Its
    # dual supergradient suggests adversarial moves far outside the local shell.
    def __init__(self,profile):
        ids=np.arange(4096)
        ids=ids[np.isin(ids%16,[0,5,10] if profile=="zero" else [0,1,2,4,8,5,10])]
        ids=ids[((ids>>9)&(ids>>11)&1)==0]
        V=(ids[None,:]>>np.arange(12)[:,None])&1
        eq=np.vstack((np.ones(len(ids),int),V))
        eqk=[-2]+[-1]*12
        if profile=="diagonal":
            eq=np.vstack((eq,V[0]*V[2]-V[1]*V[3]))
            eqk.append(0)
        self.M=np.column_stack((eq,eqk))
        self.r=np.array([1]+[0]*(len(self.M)-1))
        z=np.array([V[a]*V[b] for a,b in E[4:28]])
        odd=base[4:28]%2
        self.H=np.column_stack((z*(2*odd-1)[:,None],1-odd))
        self.spM,self.spH=csr_matrix(self.M),csr_matrix(self.H)
        self.c=np.array([0]*len(ids)+[-1])
        self.cache={}
    def solve(self,x):
        key=tuple(map(int,x))
        if key in self.cache: return self.cache[key]
        L=lengths(x); b=L[4:28]//2
        rr=linprog(self.c,A_ub=self.spH,b_ub=b,A_eq=self.spM,b_eq=self.r,
                   method='highs-ds')
        assert rr.success,rr.message
        nz=np.flatnonzero(rr.x>0)
        D,w=integral(rational(rr.x[nz]))
        assert nz[-1]==len(self.c)-1
        K=F(int(w[-1]),D)
        assert np.all(w>=0) and np.array_equal(self.M[:,nz]@w,D*self.r)
        assert np.all(self.H[:,nz]@w<=D*b)
        T,du=integral(rational([*rr.eqlin.marginals,*rr.ineqlin.marginals]))
        v,u=du[:len(self.r)],du[len(self.r):]
        assert np.all(u<=0) and np.all(v@self.M+u@self.H<=T*self.c)
        assert F(int(v@self.r+u@b),T)==-K
        assert parity_girth(L)>=13
        grad=np.array(-u,dtype=float)/T
        self.cache[key]=(K,grad)
        return K,grad

zero,diagonal=CapLP("zero"),CapLP("diagonal")
print("control K (zero profile, best diagonal):",
      zero.solve(B)[0],diagonal.solve(B)[0],flush=True)

def choose(cost):
    rr=milp(cost,integrality=np.ones(24),bounds=Bounds(np.zeros(24),U),
            constraints=lincon,options={'mip_rel_gap':0.0,'time_limit':2.0})
    if rr.x is None: return None
    x=np.rint(rr.x).astype(int)
    assert np.all(A@x>=h) and np.all((0<=x)&(x<=U))
    return x

best=None
trials=Counter()
pool=[B.copy()]
rare={}
for epoch in range(10000):
    if monotonic()-start>225: break
    if epoch%4==0:
        x=choose(np.exp(rng.uniform(-2.2,2.2,24)))
        if x is None: continue
    else:
        x=pool[rng.integers(len(pool))].copy()
    for step in range(5):
        val,grad=zero.solve(x)
        if best is None or val<best:
            best=val
            print("new smallest zero-profile K",str(val),"decrements",
                  int(np.maximum(B-x,0).sum()),"lengths",lengths(x).tolist(),flush=True)
        if val<5:
            tup=tuple(map(int,x))
            if tup not in rare:
                dv=diagonal.solve(x)[0]
                rare[tup]=dv
                print("zero profile fails; full diagonal K",str(dv),"cap",lengths(x).tolist(),flush=True)
                if dv<5: break
        if not grad.any(): break
        jitter=np.exp(rng.uniform(-2.5,2.5,24))
        eta=[0.0003,0.02,0.1,0.5][rng.integers(4)]
        cost=grad+eta*np.max(grad)*jitter
        new=choose(cost)
        if new is None or np.array_equal(new,x): break
        x=new
    kval=zero.solve(x)[0]
    trials[kval]+=1
    if len(pool)<100 or rng.random()<0.2:
        if len(pool)>=100: pool.pop(rng.integers(1,len(pool)))
        pool.append(x.copy())
    if any(v<5 for v in rare.values()): break
    if len(zero.cache)>=3500: break

freq=Counter(v[0] for v in zero.cache.values())
print("distinct exact cap LP optima:",len(zero.cache),"by smallest K:",
      [(str(a),b) for a,b in sorted(freq.items())[:20]])
print("zero-profile failures",len(rare),"best diagonal among failures",
      str(min(rare.values())) if rare else None)
print("worst zero-profile cap:",lengths(min(zero.cache,key=lambda k:zero.cache[k][0])).tolist())
print("elapsed",round(monotonic()-start,1),flush=True)
```
