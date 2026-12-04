```python
from fractions import Fraction as F
from itertools import combinations
from functools import lru_cache
from math import gcd, isqrt
from time import monotonic
import numpy as np
from scipy.optimize import linprog, milp, Bounds, LinearConstraint

def sub(a,b): return tuple(x-y for x,y in zip(a,b))
def dot(a,b): return sum(x*y for x,y in zip(a,b))
def cross(a,b):
    x,y,z=a; u,v,w=b
    return (y*w-z*v,z*u-x*w,x*v-y*u)
def mask(ids): return sum(1<<int(i) for i in ids)
def bits(s):
    while s:
        b=s&-s
        yield b.bit_length()-1
        s-=b

def ring(P,ids,n):
    k=max(range(3),key=lambda j:abs(n[j]))
    q={i:(P[i][(k+1)%3],P[i][(k+2)%3]) for i in ids}
    order=sorted(q,key=q.get)
    def chain(it):
        out=[]
        for i in it:
            while len(out)>=2:
                a,b=q[out[-2]]; c,d=q[out[-1]]; e,f=q[i]
                if (c-a)*(f-b)>(d-b)*(e-a): break
                out.pop()
            out.append(i)
        return out[:-1]
    return chain(order)+chain(reversed(order))

class Catalog:
    def __init__(self,P):
        self.P=P
        self.all=(1<<len(P))-1
        assert len(P)<63
        planes={}
        for i,j,k in combinations(range(len(P)),3):
            v=cross(sub(P[j],P[i]),sub(P[k],P[i]))
            if not any(v): continue
            g=gcd(*v); n=tuple(a//g for a in v)
            h=dot(n,P[i])
            if (n,h) in planes: continue
            ds=[dot(n,p)-h for p in P]
            eq=mask(t for t,x in enumerate(ds) if x==0)
            for sign in (-1,1):
                planes[tuple(sign*x for x in n),sign*h]=(
                    mask(t for t,x in enumerate(ds) if sign*x>0),eq)
        self.n=[k[0] for k in planes]
        self.out=np.array([v[0] for v in planes.values()],dtype=np.int64)
        self.on=[v[1] for v in planes.values()]
        self.cache={}

    def closure(self,s):
        return self.all ^ int(np.bitwise_or.reduce(self.out[(self.out&s)==0],initial=0))

    def faces(self,s):
        out=[]
        for j0 in np.flatnonzero((self.out&s)==0):
            j=int(j0); e=s&self.on[j]
            if e.bit_count()<3: continue
            key=(j,e)
            if key not in self.cache:
                r=ring(self.P,list(bits(e)),self.n[j])
                terms=[cross(sub(self.P[b],self.P[r[0]]),sub(self.P[c],self.P[r[0]]))
                       for b,c in zip(r[1:],r[2:])]
                v=tuple(map(sum,zip(*terms))) if terms else (0,0,0)
                if dot(v,self.n[j])<0: v=tuple(-a for a in v)
                self.cache[key]=(v,r)
            v,r=self.cache[key]
            if any(v): out.append((v,r))
        assert len(out)>=4 and tuple(map(sum,zip(*(v for v,r in out))))==(0,0,0)
        return out

def price(N,T):
    # N and T contain outward twice-area vectors. All ranking comparisons are integer.
    normals={max(q,tuple(-x for x in q)) for n in N
             for q in [tuple(x//gcd(*n) for x in n)]}
    dirs=set()
    for a,b in combinations(normals,2):
        v=cross(a,b); g=gcd(*v)
        if g:
            q=tuple(x//g for x in v)
            dirs.add(max(q,tuple(-x for x in q)))
    ds=list(dirs); D=np.array(ds,dtype=np.int64)
    def brightness(A):
        bound=3*max(abs(x) for v in ds for x in v)*sum(max(map(abs,v)) for v in A)
        assert bound<2**63
        return np.abs(D @ np.array(A,dtype=np.int64).T).sum(axis=1).tolist()
    b=brightness(N); t=brightness(T)
    an,ad=1,0; pn,pd=1,0
    for d,u,v in zip(ds,b,t):
        if an*v>ad*u: an,ad=u,v
        s=dot(d,d)
        if pn*s>pd*u*u: pn,pd=u*u,s
    return F(an,ad),F(pn,16*pd)

def mesh(extra,L=32):
    V=[(L,L,L),(L,-L,-L),(-L,L,-L),(-L,-L,L)]
    mid=[(0,(a[1]+b[1])//2,(a[2]+b[2])//2) for a in V[:2] for b in V[2:]]
    X=list(dict.fromkeys(mid+[(0,int(y),int(z)) for y,z in extra]))
    Q=[X[i] for i in ring(X,list(range(len(X))),(1,0,0))]
    P=V+Q+[(L,0,0),(-L,0,0),(0,0,0)]
    cat=Catalog(P); C=[]; o=len(P)-1
    for side in range(2):
        ends=[2*side,2*side+1]; midpt=o-2+side
        for v,r in cat.faces(mask(ends+list(range(4,4+len(Q))))):
            if all(i in r for i in ends):
                for i,j in zip(r,r[1:]+r[:1]):
                    if i not in ends or j not in ends:
                        C.append((o,midpt,i,j))
            elif any(i in r for i in ends):
                assert len(r)==3
                C.append((o,*r))
    T=[v for v,_ in cat.faces(cat.all)]
    vols=[abs(dot(P[i],cross(P[j],P[k]))) for _,i,j,k in C]
    assert min(vols)>0 and sum(vols)==sum(max(dot(v,p) for p in P) for v in T)
    return cat,C,T

def columns(cat,C,T):
    cb=list(map(mask,C)); raw={0}
    for b in cb: raw|={s|b for s in raw}
    closed={cat.closure(s) for s in raw if s}
    whole=price(T,T)[1]
    cols=[]
    for s in sorted(closed):
        N=[v for v,_ in cat.faces(s)]
        a,p=price(N,T)
        cols.append((mask(i for i,b in enumerate(cb) if (b&s)==b),a,p/whole))
    return cols

def discrete_check(ms,cost,M):
    h=F(1,2); n=len(M)
    lp=linprog(list(map(float,cost)),A_ub=-M,b_ub=-np.ones(n),bounds=(0,None),method='highs')
    assert lp.success
    y=[F(max(0.,-x)).limit_denominator(10**8) for x in lp.ineqlin.marginals]
    scale=max([F(1)]+[sum(y[i] for i in bits(m))/a for m,a in zip(ms,cost)])
    y=[v/scale for v in y]
    @lru_cache(None)
    def dual(m): return sum((y[i] for i in bits(m)),F(0))
    assert all(dual(m)<=v for m,v in zip(ms,cost))
    root=(1<<n)-1
    if dual(root)>=h: return dual(root),None,0
    bybit=[[j for j,m in enumerate(ms) if m&(1<<i) and cost[j]<h] for i in range(n)]
    failed={}; nodes=0
    def search(rem,budget):
        nonlocal nodes
        nodes+=1
        if dual(rem)>=budget or failed.get(rem,F(0))>=budget: return None
        if not rem: return ()
        i=min(bits(rem),key=lambda i:len(bybit[i]))
        choices={}
        for j in bybit[i]:
            rest=rem&~ms[j]
            if cost[j]+dual(rest)<budget and (rest not in choices or cost[j]<cost[choices[rest]]):
                choices[rest]=j
        for rest,j in sorted(choices.items(),key=lambda z:(cost[z[1]]+dual(z[0]),z[0].bit_count())):
            path=search(rest,budget-cost[j])
            if path is not None: return (j,)+path
        failed[rem]=budget
        return None
    witness=search(root,h)
    return dual(root),witness,nodes

def run(q):
    cat,C,T=mesh(q); cols=columns(cat,C,T)
    ms,a,p=map(list,zip(*cols))
    M=np.array([[(m>>i)&1 for m in ms] for i in range(len(C))],dtype=float)
    lb,path,nodes=discrete_check(ms,a,M)
    reg=np.sqrt(list(map(float,p)))
    ip=milp(reg,integrality=np.ones(len(ms)),bounds=Bounds(0,1),
            constraints=LinearConstraint(M,1,np.inf),options=dict(mip_rel_gap=0.))
    assert ip.success
    idx=np.flatnonzero(ip.x>.5)
    assert np.all(M[:,idx].sum(axis=1)>=1)
    S=10**14
    def upper(x):
        k=isqrt(x.numerator*S*S//x.denominator)
        return F(k+int(k*k*x.denominator<x.numerator*S*S),S)
    ub=sum(upper(p[j]) for j in idx)
    info=(len(C),len(ms),lb,nodes,ub)
    if path is not None:
        print("AFFINE SCREEN HIT",q,"cost",sum(a[j] for j in path),
              "columns",[(ms[j],str(a[j])) for j in path],flush=True)
        regfloor=[F(isqrt(x.numerator*S*S//x.denominator),S) for x in p]
        rl,rpath,rnodes=discrete_check(ms,regfloor,M)
        print("regular floor-price search",str(rl),rnodes,
              None if rpath is None else [(ms[j],str(p[j])) for j in rpath],flush=True)
    if ub<F(1,2):
        print("STRICT EUCLIDEAN HIT",q,cat.P,C,[(ms[j],str(p[j])) for j in idx],flush=True)
    return info,path is None

rng=np.random.default_rng(815023)
L=32; star=np.array([(L,0),(0,L),(-L,0),(0,-L)])
tic=monotonic(); results=[]; seen=set()
for k in range(80):
    if k==0: Q=star
    elif k<=8:
        Q=star.copy()
        for j in range((k-1)%4+1):
            Q[j]+=np.roll(star[j],1)*((k-1)//4+1)//8
    elif k%3==0: Q=star*rng.integers(32,49,size=(4,1))//32
    else: Q=star+rng.integers(-7,12,(4,2))
    q=tuple(map(tuple,Q.tolist()))
    if q in seen: continue
    seen.add(q)
    info,excluded=run(q)
    results.append((k,q,info,excluded))
    if k<9 or not excluded or k%10==0:
        n,c,lb,nodes,ub=info
        print(k,"cells/columns",n,c,"exact affine dual",str(lb),"branch nodes",nodes,
              "regular feasible",float(ub),"affine excluded",excluded,flush=True)
    if info[-1]<F(1,2) or monotonic()-tic>185: break
print("distinct meshes",len(results),"exact affine mesh exclusions",sum(r[3] for r in results))
if len(results)>1:
    print("lowest nonbaseline regular feasible",min(results[1:],key=lambda r:r[2][-1]))
    print("lowest nonbaseline affine dual",min(results[1:],key=lambda r:r[2][2]))
print("seconds",round(monotonic()-tic,2))
```
