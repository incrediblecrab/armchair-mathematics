```python
import itertools as it
import math, time
from fractions import Fraction as F
from collections import Counter, defaultdict, deque

import numpy as np
from scipy.optimize import linprog
from scipy.sparse import coo_matrix

start = time.monotonic()
pairs = list(it.combinations(range(4), 2))
S4 = list(it.permutations(range(4)))
def perm(x,p): return tuple(x[j] for j in p)
def orient(x): return x if next(v for v in x if v)>0 else tuple(-v for v in x)
W = [orient(tuple(int(k==i)-int(k==j) for k in range(4))) for i,j in pairs]
W += [tuple(1 if k in (0,j) else -1 for k in range(4)) for j in (1,2,3)]
W += [orient(tuple(3 if k==i else -1 for k in range(4))) for i in range(4)]
tau = [sum(max(0,x) for x in w) for w in W]
Q = [tuple(-w[i]*w[j] for i,j in pairs) for w in W]
axisact = {p:tuple(W.index(orient(perm(w,p))) for w in W) for p in S4}
def perm_edges(h,p): return tuple(h[pairs.index(tuple(sorted((p[i],p[j]))))] for i,j in pairs)

# For ANY normalized metric h and every direction, put x=Qh/tau².
# 1/sqrt(x) >= (3-x)/2. The surrogate price is affine in ALL six h's.
# Thus it suffices to check 11 binary-graph orbits, including nonmetrics:
# for each assignment its surrogate cost is affine on the entire edge cube.
graphs = []
for h in it.product(range(2),repeat=6):
    if min(perm_edges(h,p) for p in S4)!=h: continue
    H = tuple(p for p in S4 if perm_edges(h,p)==h)
    price = [F(3*t*t-sum(a*b for a,b in zip(q,h)),2*t*t) for q,t in zip(Q,tau)]
    assert min(price)>=1
    graphs.append((h,H,price))
graphs.sort(key=lambda g:(-sum(g[0]),g[0]))
assert len(graphs)==11

types=[]
for k in (1,2,3):
    vs=[tuple(2*b for b in a) for a in it.product(range(2),repeat=4) if sum(a)==k]
    if k!=2: types.append((k,vs))
    else:
        for i,b in it.product(range(4),range(2)):
            types.append((k,[(1,1,1,1)]+[v for v in vs if v[i]==2*b]))
typeID={tuple(sorted(vs)):j for j,(_,vs) in enumerate(types)}
def chart(w):
    if 0 in w:
        i,j=[r for r in range(4) if w[r]==0]
        return 2,lambda v:(v[i],v[j])
    if max(map(abs,w))==1:
        i,j=[r for r in range(4) if w[r]==1]
        k,l=[r for r in range(4) if w[r]==-1]
        return 8,lambda v:(v[i]-v[j],v[k]-v[l])
    i,j,k=[r for r in range(4) if abs(w[r])==1]
    return 6,lambda v:(v[i]-v[k],v[j]-v[k])
def cross(a,b,p): return (b[0]-a[0])*(p[1]-a[1])-(b[1]-a[1])*(p[0]-a[0])
def hull(ps):
    ps=sorted(set(ps))
    def half(seq):
        h=[]
        for p in seq:
            while len(h)>=2 and cross(h[-2],h[-1],p)<=0:h.pop()
            h.append(p)
        return h[:-1]
    return half(ps)+half(reversed(ps))
def edges(p):return zip(p,p[1:]+p[:1])
def area(p):return F(sum(x*w-y*z for (x,y),(z,w) in edges(p)),2)
def split(p,h,s):
    a,b,c=h; out=[]
    for A,B in edges(p):
        u,v=(s*(a*x+b*y-c) for x,y in (A,B))
        if u>=0:out.append(A)
        if u*v<0:out.append(tuple((u*y-v*x)/(u-v) for x,y in zip(A,B)))
    return out
def template(w):
    den,pr=chart(w); ps=[hull(map(pr,vs)) for _,vs in types]
    sq=[(F(0),F(0)),(F(1),F(0)),(F(1),F(1)),(F(0),F(1))]
    cuts=set()
    for p in ps:
        for (x,y),(z,v) in edges(p):
            a,b=y-v,z-x; g=math.gcd(a,b)*(1 if (a,b)>(0,0) else -1)
            a,b=a//g,b//g
            vals=[a*i+b*j for i,j in sq]
            cuts.update((a,b,c) for c in range(int(min(vals))+1,int(max(vals))))
    atoms=[sq]
    for h in sorted(cuts):
        a,b,c=h; new=[]
        for p in atoms:
            vals=[a*x+b*y-c for x,y in p]
            if min(vals)<0<max(vals):new.extend((split(p,h,-1),split(p,h,1)))
            else:new.append(p)
        atoms=new
    weights=[area(p) for p in atoms]
    centers=[tuple(sum(x)/len(p) for x in zip(*p)) for p in atoms]
    pats=[]
    for p in ps:
        xs,ys=zip(*p)
        pat=[(i,j,m) for i in range(min(xs),max(xs)) for j in range(min(ys),max(ys))
             for m,(x,y) in enumerate(centers) if all(cross(a,b,(i+x,j+y))>0 for a,b in edges(p))]
        assert sum(weights[m] for _,_,m in pat)==area(p)
        pats.append(pat)
    return den,pr,pats,weights
tpl=[template(w) for w in W]

class Mesh:
    def __init__(self,n):
        C=[]
        for j,(k,vs) in enumerate(types):
            for x,y,z in it.combinations(range(n-k+3),3):
                C.append((j,tuple(2*v for v in (x,y-x-1,z-y-1,n-k+2-z))))
        self.n=n; self.C=C
        ix={c:k for k,c in enumerate(C)}
        self.act={}
        for p in S4:
            tp=[typeID[tuple(sorted(perm(v,p) for v in vs))] for _,vs in types]
            self.act[p]=np.array([ix[tp[s],perm(m,p)] for s,m in C],dtype=int)
        self.raw=[]
        for den,pr,pats,ws in tpl:
            lookup={}; inc=defaultdict(list); pid=[]
            for s,m in C:
                x,y=pr(m)
                fp=tuple(sorted((x+i,y+j,h) for i,j,h in pats[s]))
                if fp not in lookup:
                    j=lookup[fp]=len(lookup)
                    for a in fp:inc[a].append(j)
                pid.append(lookup[fp])
            D=math.lcm(*(w.denominator for w in ws))
            iw=[int(w*D) for w in ws]
            mass=Counter()
            for (_,_,h),fs in inc.items():mass[tuple(fs)]+=iw[h]
            assert sum(mass.values())==D*den*n*n
            self.raw.append((np.array(pid),mass,D*den*n*n))
        self.cache={}
    def quotient(self,H):
        if H in self.cache:return self.cache[H]
        _,oid,counts=np.unique(np.minimum.reduce([self.act[p] for p in H]),
                               return_inverse=True,return_counts=True)
        A=[]
        for d in range(13):
            orb={axisact[p][d] for p in H}
            if min(orb)!=d:continue
            pid,mass,den=self.raw[d]
            stab=[p for p in H if axisact[p][d]==d]
            mins=np.minimum.reduce([pid[self.act[p]] for p in stab])
            canon=np.zeros(pid.max()+1,dtype=int);canon[pid]=mins
            assert np.array_equal(canon[pid],mins)
            _,gid=np.unique(canon,return_inverse=True)
            loads=[Counter() for _ in range(gid.max()+1)]
            for j,o in zip(gid[pid].tolist(),oid.tolist()):loads[j][o]+=1
            gmass=Counter()
            for js,v in mass.items():gmass[tuple(sorted({int(gid[j]) for j in js}))]+=v
            A.append((d,len(orb),loads,gmass,den))
        self.cache[H]=counts.tolist(),A
        return counts.tolist(),A

# Integer Dinic, to allow exact capacities far beyond SciPy's 32-bit flow.
def deficit(loads,mass,den,w,p,B):
    demand=[sum(a*w[o] for o,a in row.items()) for row in loads]
    caps=[int(F(v,den)*p*B) for v in mass.values()]
    k=len(loads); s=k+len(caps); t=s+1
    adj=[[] for _ in range(t+1)]
    def arc(u,v,c):
        if c:
            a=[v,c,None]; b=[u,0,a]; a[2]=b
            adj[u].append(a); adj[v].append(b)
    for j,c in enumerate(demand):arc(s,j,c)
    for i,(js,c) in enumerate(zip(mass,caps)):
        arc(k+i,t,c)
        for j in js:arc(j,k+i,min(c,demand[j]))
    left=sum(demand)
    while left:
        level=[-1]*(t+1);level[s]=0; queue=deque([s])
        while queue:
            u=queue.popleft()
            for v,c,_ in adj[u]:
                if c and level[v]<0:level[v]=level[u]+1;queue.append(v)
        if level[t]<0:break
        ptr=[0]*(t+1)
        def dfs(u,z):
            if u==t:return z
            while ptr[u]<len(adj[u]):
                e=adj[u][ptr[u]];v,c,_=e
                if c and level[v]==level[u]+1:
                    f=dfs(v,min(c,z))
                    if f:e[1]-=f;e[2][1]+=f;return f
                ptr[u]+=1
            return 0
        while left:
            f=dfs(s,left)
            if not f:break
            left-=f
    # Break edge-reference cycles before the next flow.
    for row in adj:
        for e in row:e[2]=None
    return left

def test(M,H,price,limit):
    counts,A=M.quotient(H); var=len(counts)
    ii=[];jj=[];vv=[];ub=[]
    unit=6*M.n**3
    def ent(i,j,v):ii.append(i);jj.append(j);vv.append(v)
    for d,_,loads,mass,den in A:
        off=len(ub);ub.extend([0]*len(loads))
        for j,row in enumerate(loads):
            for o,a in row.items():ent(off+j,o,a)
        for js,c in mass.items():
            r=len(ub);ub.append(float(F(c,den)*price[d]*unit))
            for j in js:
                ent(r,var,1);ent(off+j,var,-1);var+=1
    mat=coo_matrix((vv,(ii,jj)),shape=(len(ub),var)).tocsr()
    res=linprog(np.r_[-np.array(counts,dtype=float),np.zeros(var-len(counts))],
                A_ub=mat,b_ub=ub,bounds=(0,None),method="highs",
                options={'time_limit':limit})
    if not res.success:return None,res.message,None
    trial=res.x[:len(counts)]/unit
    # The grid here uses original elementary atoms, NOT pooled orbit atoms.
    L=math.lcm(*[(v*price[d]/(den*M.n*M.n)).denominator
                 for d,(den,_,_,ws) in enumerate(tpl) for v in ws])
    B=L*10**10
    w=[max(0,int(round(float(x)*B))) for x in trial]
    losses=[a*deficit(loads,mass,den,w,price[d],B) for d,a,loads,mass,den in A]
    raw=F(sum(a*b for a,b in zip(counts,w))-sum(losses),B)
    return F(math.ceil(raw*L),L),-res.fun/unit,L

for n in (8,10,12,16,20,24):
    if time.monotonic()-start>232:break
    M=Mesh(n)
    cert=[]; fail=[]
    for h,H,p in graphs:
        left=272-(time.monotonic()-start)
        if left<5:break
        bound,opt,L=test(M,H,p,min(24,left))
        name=''.join(map(str,h))
        print("n",n,"vertex",name,"group",len(H),"LP",opt,"exact grid lower",bound,
              "denominator",L,flush=True)
        if bound is not None and bound>=F(1,2):cert.append(name)
        else:fail.append(name)
    print("ALL-METRIC certificate",n,len(cert)==11,"certified binary graph orbits",
          len(cert),"failed",fail,flush=True)
```
