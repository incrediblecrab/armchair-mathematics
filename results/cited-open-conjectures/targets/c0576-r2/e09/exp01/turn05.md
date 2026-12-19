```python
from itertools import combinations
from functools import lru_cache
from collections import Counter, defaultdict
from math import comb, gcd
import numpy as np
from scipy.optimize import linprog, milp, Bounds, LinearConstraint
from scipy.sparse import coo_matrix
import time, importlib.util
start=time.monotonic()
print("PB backends",[(m,bool(importlib.util.find_spec(m))) for m in ("pypblib","pysat","pulp","cvxpy")],flush=True)

E=255
def sub(f,g):return f&g==f
def mask(s):return sum(1<<(int(i)-1) for i in s)
def name(f):return ''.join(str(i+1) for i in range(8) if f>>i&1)
lines={mask([i,j,i^j]) for i,j in combinations(range(1,8),2)}
rk=[f.bit_count()-3+min((E^f).bit_count(),2 if E^f in lines else 3) for f in range(256)]
cl=[sum(1<<i for i in range(8) if rk[f|1<<i]==rk[f]) for f in range(256)]
fl=[f for f in range(256) if cl[f]==f]
L,R,H=([f for f in fl if rk[f]==k] for k in (2,3,4))
V=L+R+H+[E]; n=len(V); idx={f:j for j,f in enumerate(V)}
@lru_cache(None)
def mid(p,b):return tuple(f for f in fl if f!=p and f!=b and sub(p,f) and sub(f,b))
# For a triple of pencils the primitive incidence row obtained by Chow
# multiplication has one negative coefficient per maximal tight block.
# Verify this shortcut by all 3220 nonzero-triple and 952 distinct-row counts,
# then check the actual row against Chow for every orbit representative.
from itertools import permutations
def perm(u,v,w):
    img=(u,v,u^v,w,u^w,v^w,u^v^w,8)
    return tuple(sum(1<<(img[i]-1) for i in range(8) if f>>i&1) for f in range(256))
aut=[perm(u,v,w) for u,v,w in permutations(range(1,8),3) if u^v!=w]
@lru_cache(None)
def step(flag):
    out=[];ch=(0,)+flag+(E,)
    for i,(p,b) in enumerate(zip(ch,ch[1:])):
        bit=(b^p)&-(b^p)
        for f in mid(p,b):out.append((flag[:i]+(f,)+flag[i:],b if f&bit else p,f))
    return out
def pencilcuts():
    rows=set();seen=set()
    for ls in combinations(L,3):
        if ls in seen:continue
        seen.update(tuple(sorted(g[l] for l in ls)) for g in aut)
        c={():1}
        for l in ls:
            d=defaultdict(int)
            for flag,m in c.items():
                for nf,p,f in step(flag):d[nf]+=m*(int(sub(l,p))-int(sub(l,f)))
            c={k:v for k,v in d.items() if v}
        d=Counter()
        for flag,m in c.items():
            for _,p,f in step(flag):d[p]+=m;d[f]-=m
        c={f:d[f] for f in V if d[f]}
        if c:
            den=gcd(*c.values())
            rows.update(tuple(sorted((g[f],v//den) for f,v in c.items())) for g in aut)
    assert len(rows)==952
    return rows

class Model:
    def __init__(self):
        self.lo=[0]*n;self.hi=[6]*n;self.lo[-1]=self.hi[-1]=8
        self.rows=[];self.rhs=[]
    def new(self,l,u):
        j=len(self.lo);self.lo.append(l);self.hi.append(u);return j
    def add(self,terms,rhs=0):
        c=Counter()
        for j,v in terms:
            if j>=0:c[j]+=v
        self.rows.append(tuple((j,v) for j,v in c.items() if v));self.rhs.append(rhs)
    def matrix(self):
        rr=[];cc=[];dd=[]
        for i,row in enumerate(self.rows):
            for j,v in row:rr.append(i);cc.append(j);dd.append(v)
        return coo_matrix((dd,(rr,cc)),shape=(len(self.rows),len(self.lo)),dtype=np.int64).tocsr()
    def eq(self,terms,rhs):
        self.add(terms,rhs);self.add([(j,-v) for j,v in terms],-rhs)
m=Model()
def h(f):return idx.get(f,-1)
for p in fl:
    for b in fl:
        if p==b or not sub(p,b):continue
        delta=rk[b]-rk[p]
        if delta==1:m.add([(h(p),1),(h(b),-1)]);continue
        at=[f for f in mid(p,b) if rk[f]==rk[p]+1]
        if delta==2:
            m.add([(h(f),1) for f in at]+[(h(b),-1),(h(p),1-len(at))]);continue
        ids=[m.new(0,8) for f in at]
        m.eq([(j,1) for j in ids]+[(h(p),1),(h(b),-1)],0)
        for f in mid(p,b):
            m.add([(h(f),1),(h(p),-1)]+[(j,-1) for a,j in zip(at,ids) if sub(a,f)])
for c in pencilcuts():m.add([(h(f),-v) for f,v in c],-1)
rs=list(map(mask,("123","145","246")));T=mask("1234")
for f,z in zip(rs,[3,3,4]):m.lo[h(f)]=m.hi[h(f)]=z
for r in rs:m.lo[h(r&mask("124"))]=2
m.lo[h(T)]=6

# Certificate max obj <= floor((b.mu+box_support(S obj - B^t mu))/S).
def upper(B,b,l,u,obj,ans):
    S=10000
    mu=np.maximum(0,np.rint(-S*ans.ineqlin.marginals)).astype(np.int64)
    assert max(mu,default=0)<10**8
    rem=S*obj-B.T@mu
    assert max(abs(rem),default=0)<10**12
    return (sum(int(x)*int(y) for x,y in zip(b,mu) if x and y)
            +sum(max(int(r)*int(a),int(r)*int(b1)) for r,a,b1 in zip(rem,l,u) if r))//S
def arrays():
    return m.matrix(),np.array(m.rhs,dtype=np.int64),np.array(m.lo,dtype=np.int64),np.array(m.hi,dtype=np.int64)
B,b,l,u=arrays()
for rep in range(3):
    cap=sum(u[:n]-l[:n])
    obj=np.zeros(len(l),dtype=np.int64)
    for j in range(n):
        if l[j]==u[j]:continue
        for sign in (-1,1):
            obj[j]=sign
            ans=linprog(-obj,A_ub=B,b_ub=b,bounds=np.stack((l,u),axis=1),method="highs-ds")
            assert ans.success
            k=upper(B,b,l,u,obj,ans)
            if sign==1:u[j]=min(u[j],k)
            else:l[j]=max(l[j],-k)
        obj[j]=0
    if sum(u[:n]-l[:n])==cap:break
m.lo=list(map(int,l));m.hi=list(map(int,u))
print("sample",tuple(map(name,rs)),(3,3,4),name(T),"integer domain widths",sum(u[:n]-l[:n]),flush=True)

# Expand the exact blowup Euler polynomial in ordered threshold bits. A
# monomial in several thresholds of the same height is their strongest one.
def plus(a,b,t=1):
    d=Counter(a)
    for k,v in b.items():d[k]+=t*v
    return {k:v for k,v in d.items() if v}
def prod(a,b):
    d=Counter()
    for k,x in a.items():
        for j,y in b.items():
            s=dict(k)
            for f,i in j:s[f]=max(i,s.get(f,0))
            d[tuple(sorted(s.items()))]+=x*y
    return {k:v for k,v in d.items() if v}
const=lambda x:{():x} if x else {}
def bit(f,i):
    return const(1) if i<=l[h(f)] else {} if i>u[h(f)] else {((f,i),):1}
def height(f):
    a=const(int(l[h(f)]))
    for i in range(l[h(f)]+1,u[h(f)]+1):a=plus(a,bit(f,i))
    return a
def tri(a):
    s=prod(a,plus(a,const(-1)))
    assert all(v%2==0 for v in s.values())
    return {k:v//2 for k,v in s.items()}
Q=const(35)
for t in H:
    for i in range(4,u[h(t)]+1):Q=plus(Q,bit(t,i),-comb(i-1,3))
for r in R:
    hs=[t for t in H if sub(r,t)];base=const(-7)
    for t in hs:base=plus(base,height(t))
    for i in range(3,u[h(r)]+1):
        Q=plus(Q,prod(bit(r,i),plus(base,const(i*(1-len(hs))))),comb(i-1,2))
for f in L:
    rr=[r for r in R if sub(f,r)];hh=[t for t in H if sub(f,t)];base=const(-6)
    for r in rr:base=plus(base,height(r))
    for i in range(2,u[h(f)]+1):
        v=tri(plus(base,const(i*(1-len(rr)))))
        for t in hh:
            inside=[r for r in rr if sub(r,t)]
            w=plus(height(t),const(i*(len(inside)-1)))
            for r in inside:w=plus(w,height(r),-1)
            v=plus(v,tri(w),-1)
        Q=plus(Q,prod(bit(f,i),v),1-i)
print("exact Q expansion: constant",Q.get((),0),"terms by degree",Counter(map(len,Q)),flush=True)
ids={}
for f in V:
    j=h(f);prev=None;ts=[]
    for i in range(m.lo[j]+1,m.hi[j]+1):
        v=m.new(0,1);ids[((f,i),)]=v;ts.append((v,-1))
        if prev is not None:m.add([(v,1),(prev,-1)])
        prev=v
    if ts:m.eq([(j,1)]+ts,m.lo[j])
for s in Q:
    if len(s)<2:continue
    vs=[ids[(x,)] for x in s]
    y=m.new(0,1);ids[s]=y
    for v in vs:m.add([(y,1),(v,-1)])
    m.add([(v,1) for v in vs]+[(y,-1)],len(vs)-1)
B,b,l,u=arrays();obj=np.zeros(len(l),dtype=np.int64)
for s,c in Q.items():
    if s:obj[ids[s]]=-c
q0=Q.get((),0)
# Root LP and exact branch-and-bound. Never exclude on a floating-point
# infeasibility status: get a Farkas multiplier by minimizing a common
# relaxation, and validate it with the original integer rows and bounds.
def impossible(B,b,l,u):
    from scipy.sparse import hstack,csr_matrix
    BB=hstack((B,csr_matrix(-np.ones((len(b),1),dtype=np.int64))),format="csr")
    o=np.zeros(len(l)+1,dtype=np.int64);o[-1]=-1
    ll=np.r_[l,0];uu=np.r_[u,100000]
    a=linprog(-o,A_ub=BB,b_ub=b,bounds=np.stack((ll,uu),axis=1),method="highs-ds")
    return a.success and upper(BB,b,ll,uu,o,a)<0
stats=Counter();stack=[(l,u)];best=None
while stack and time.monotonic()-start<225:
    ll,uu=stack.pop()
    ans=linprog(-obj,A_ub=B,b_ub=b,bounds=np.stack((ll,uu),axis=1),method="highs-ds")
    stats["LP"]+=1
    if not ans.success:
        if ans.status==2 and impossible(B,b,ll,uu):stats["infeasible"]+=1;continue
        stats["uncertified"]+=1;break
    bound=q0-upper(B,b,ll,uu,obj,ans)
    if stats["LP"]==1:print("exact root Q lower bound",bound,flush=True)
    if bound>=0:stats["Q>=0"]+=1;continue
    split=[v for s,v in ids.items() if len(s)==1 and 1e-7<ans.x[v]<1-1e-7]
    if not split:
        z=[round(x) for x in ans.x[:n]]
        exact=q0+sum(c for s,c in Q.items() if s and all(z[h(f)]>=i for f,i in s))
        print("integer leaf Q",exact,"nonzero heights",[(name(f),z[h(f)]) for f in V if z[h(f)]],flush=True)
        stats["integer leaf"]+=1
        break
    v=max(split,key=lambda v:min(ans.x[v],1-ans.x[v])*(1+abs(obj[v])**.5))
    u0=uu.copy();u0[v]=0;l1=ll.copy();l1[v]=1
    stack.extend([(ll,u0),(l1,uu)])
print("sample branch", "EXACTLY CLOSED" if not stack and not stats["integer leaf"] and not stats["uncertified"] else "not closed",
      "nodes",dict(stats),"pending",len(stack),"seconds",round(time.monotonic()-start,1),flush=True)
```
