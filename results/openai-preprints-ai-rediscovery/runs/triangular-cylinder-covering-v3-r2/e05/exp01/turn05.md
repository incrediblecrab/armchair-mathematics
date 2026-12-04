```python
import itertools as it
import math, time
from collections import defaultdict, Counter
from fractions import Fraction as F

import numpy as np
from scipy.optimize import milp, Bounds, LinearConstraint, minimize
from scipy.sparse import coo_matrix

start = time.monotonic()
pairs = list(it.combinations(range(4),2))
def orient(w):
    return w if next(x for x in w if x)>0 else tuple(-x for x in w)
W = [orient(tuple(int(k==i)-int(k==j) for k in range(4))) for i,j in pairs]
W += [orient(tuple(1 if k in (0,j) else -1 for k in range(4))) for j in (1,2,3)]
W += [orient(tuple(3 if k==i else -1 for k in range(4))) for i in range(4)]
tau = np.array([sum(max(x,0) for x in w) for w in W])
Q = np.array([[-w[i]*w[j] for i,j in pairs] for w in W])
def perm(v,p): return tuple(v[i] for i in p)
id4 = (0,1,2,3)
flip = (1,0,3,2)
klein = [id4,flip,(2,3,0,1),(3,2,1,0)]

types = []
for k in (1,2,3):
    verts = [tuple(2*b for b in a) for a in it.product(range(2),repeat=4) if sum(a)==k]
    if k!=2:
        types.append((k,verts))
    else:
        for i,b in it.product(range(4),range(2)):
            types.append((k,[(1,1,1,1)]+[v for v in verts if v[i]==2*b]))
typeID = {tuple(sorted(vs)):j for j,(_,vs) in enumerate(types)}
def chart(w):
    if 0 in w:
        i,j = [t for t in range(4) if not w[t]]
        return 0,lambda v:(v[i],v[j])
    if max(map(abs,w))==1:
        i,j = [t for t in range(4) if w[t]==1]
        k,l = [t for t in range(4) if w[t]==-1]
        return 1,lambda v:(v[i]-v[j],v[k]-v[l])
    i,j,k = [t for t in range(4) if abs(w[t])==1]
    return 2,lambda v:(v[i]-v[k],v[j]-v[k])

def cross(a,b,p):
    return (b[0]-a[0])*(p[1]-a[1])-(b[1]-a[1])*(p[0]-a[0])
def hull(points):
    ps = sorted(set(points))
    def half(seq):
        h = []
        for p in seq:
            while len(h)>=2 and cross(h[-2],h[-1],p)<=0: h.pop()
            h.append(p)
        return h[:-1]
    return tuple(half(ps)+half(reversed(ps)))
def edges(p): return zip(p,p[1:]+p[:1])
def area(p): return F(sum(x*w-y*z for (x,y),(z,w) in edges(p)),2)
def clip(p,h,s):
    a,b,c=h; r=[]
    for A,B in edges(p):
        u,v=(s*(a*x+b*y-c) for x,y in (A,B))
        if u>=0:r.append(A)
        if u*v<0:r.append(tuple((u*y-v*x)/(u-v) for x,y in zip(A,B)))
    return r
def template(w):
    t,proj=chart(w)
    ps=[hull(map(proj,vs)) for _,vs in types]
    sq=[(F(0),F(0)),(F(1),F(0)),(F(1),F(1)),(F(0),F(1))]
    cuts=set()
    for p in ps:
        for (x,y),(z,v) in edges(p):
            a,b=y-v,z-x
            g=math.gcd(a,b)*(1 if (a,b)>(0,0) else -1)
            a,b=a//g,b//g
            vals=[a*i+b*j for i,j in sq]
            cuts.update((a,b,c) for c in range(int(min(vals))+1,int(max(vals))))
    atoms=[sq]
    for h in sorted(cuts):
        a,b,c=h; new=[]
        for p in atoms:
            vals=[a*x+b*y-c for x,y in p]
            if min(vals)<0<max(vals):new.extend((clip(p,h,1),clip(p,h,-1)))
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
    return t,proj,pats,weights

tpl=[template(w) for w in W]

class Instance:
    def __init__(self,n,H):
        self.n=n
        C=[]; seam=[]
        for j,(k,vs) in enumerate(types):
            N=n-k
            for x in range(N+1):
                for y in range(N-x+1):
                    for z in range(N-x-y+1):
                        m=tuple(2*v for v in (x,y,z,N-x-y-z))
                        C.append((j,m))
                        ss=[m[0]+m[1]+v[0]+v[1] for v in vs]
                        seam.append((min(ss),max(ss)))
        assert all(not l<n<u for l,u in seam)
        self.seam=seam
        ix={c:i for i,c in enumerate(C)}
        acts=[]; actsW=[]
        for p in H:
            permT=[typeID[tuple(sorted(perm(v,p) for v in vs))] for _,vs in types]
            acts.append([ix[permT[j],perm(m,p)] for j,m in C])
            actsW.append([W.index(orient(perm(w,p))) for w in W])
        self.rows=[k for k in range(len(C)) if k==min(s[k] for s in acts)]
        self.lits=[None]*13
        self.mass={}
        self.orbs={}
        off=0
        for r in range(13):
            orb=sorted(set(a[r] for a in actsW))
            if r!=orb[0]:continue
            self.orbs[r]=orb
            t,proj,pats,weights=tpl[r]
            stab=[act for act,aw in zip(acts,actsW) if aw[r]==r]
            polyid={}; pid=[]; inc=defaultdict(list)
            for s,m in C:
                x,y=proj(m)
                fp=tuple(sorted((x+i,y+j,h) for i,j,h in pats[s]))
                if fp not in polyid:
                    z=polyid[fp]=len(polyid)
                    for atom in fp:inc[atom].append(z)
                pid.append(polyid[fp])
            canon={}
            for k,f in enumerate(pid):
                v=min(pid[a[k]] for a in stab)
                if f in canon:assert canon[f]==v
                else:canon[f]=v
            gids={v:off+i for i,v in enumerate(sorted(set(canon.values())))}
            off+=len(gids)
            fp=[gids[canon[v]] for v in pid]
            for d in orb:
                a=next(a for a,aw in zip(acts,actsW) if aw[d]==r)
                self.lits[d]=[fp[a[k]] for k in range(len(C))]
            denom=(2,8,6)[t]*n*n
            M=defaultdict(F)
            for (_,_,h),fs in inc.items():
                hits=tuple(sorted({gids[canon[f]] for f in fs}))
                M[hits]+=weights[h]/denom
            assert sum(M.values())==1
            self.mass[r]=M

    def solve(self,radius,prices,limit):
        # Freeze the original assignments outside the seam slab. Charge for
        # their union, not the sum of their footprints. All 13 labels remain
        # available everywhere inside the slab.
        n=self.n
        fixed=set()
        old=[set() for _ in range(13)]
        for k,(l,u) in enumerate(self.seam):
            d=0 if l>=n else 5
            old[d].add(self.lits[d][k])
            if l>=n+2*radius or u<=n-2*radius:
                fixed.add(self.lits[d][k])
        seed=set.union(*old)
        base=defaultdict(F); atoms=[]
        for r,M in self.mass.items():
            for js,v in M.items():
                if not fixed.isdisjoint(js):base[r]+=v
                else:atoms.append((r,js,v))
        costly=set(j for r,js,v in atoms for j in js)
        cover=set()
        for k in self.rows:
            js=tuple(sorted({f[k] for f in self.lits}))
            if all(j in costly for j in js):cover.add(js)
        # Discard cell rows implied by a smaller row.
        keep=[]
        for row in sorted(cover,key=len):
            s=frozenset(row)
            if not any(t<=s for t in keep):keep.append(s)
        ids={j:i for i,j in enumerate(sorted(set().union(*keep)))}
        pooled=defaultdict(F)
        for r,js,v in atoms:
            hit=tuple(ids[j] for j in js if j in ids)
            if hit:pooled[r,hit]+=v
        def exact_charges(sel):
            a=[F(0)]*13
            for r,M in self.mass.items():
                v=sum((v for js,v in M.items() if not sel.isdisjoint(js)),F(0))
                for i in self.orbs[r]:a[i]=v
            return a
        baseline=exact_charges(seed)
        assert sum(baseline)==F(1,2)
        off=len(ids); nv=off+len(pooled)
        rowid=[]; col=[]; val=[]; lo=[]
        def row(cols,b):
            r=len(lo); lo.append(b)
            for j,v in cols:rowid.append(r);col.append(j);val.append(v)
        for s in keep:row([(ids[j],1) for j in s],1)
        obj=np.zeros(nv)
        for k,((r,js),v) in enumerate(pooled.items(),off):
            for j in js:row([(k,1),(j,-1)],0)
            obj[k]=float(v)*sum(prices[i] for i in self.orbs[r])
        const=sum(float(v)*sum(prices[i] for i in self.orbs[r]) for r,v in base.items())
        if not keep:return baseline, const, const, 0, []
        A=coo_matrix((val,(rowid,col)),shape=(len(lo),nv)).tocsc()
        res=milp(obj,integrality=np.r_[np.ones(off),np.zeros(nv-off)],
                 bounds=Bounds(np.zeros(nv),np.ones(nv)),
                 constraints=LinearConstraint(A,lo,np.inf),
                 options={'time_limit':limit,'mip_rel_gap':0})
        dual=getattr(res,'mip_dual_bound',None)
        lb=None if dual is None else const+dual
        if res.x is None:return baseline,None,lb,len(keep),[]
        # Free footprints omitted from the rows have zero incremental cost.
        free={j for f in self.lits for j in f if j not in costly}
        selected=free|fixed|{j for j,k in ids.items() if res.x[k]>.5}
        assert all(any(f[k] in selected for f in self.lits) for k in range(len(self.seam)))
        a=exact_charges(selected)
        assert abs(sum(float(x)*p for x,p in zip(a,prices))-const-res.fun)<1e-6
        return a,const+res.fun,lb,len(keep),sorted(selected)

def gram(h):
    E=np.zeros((4,4))
    for (i,j),v in zip(pairs,h):E[i,j]=E[j,i]=v
    return (E[0,1:,None]+E[None,0,1:]-E[1:,1:])/2

def refit(a):
    coeff=tau*np.array(list(map(float,a)))
    def f(h):return (coeff/np.sqrt(np.maximum(Q@h,1e-12))).sum()
    def g(h):return (-.5*coeff/np.maximum(Q@h,1e-12)**1.5)@Q
    r=minimize(f,np.ones(6),jac=g,method='SLSQP',bounds=[(.0001,1)]*6,
               constraints=[{'type':'ineq','fun':lambda h:np.linalg.eigvalsh(gram(h))-1e-5}],
               options={'ftol':1e-12,'maxiter':200})
    h=r.x if r.success else np.ones(6)
    return h,f(h)

tasks=[(8,klein,4),(8,[id4,flip],4),(8,[id4],2),(10,klein,5),
       (12,klein,2),(12,klein,6),(16,klein,2),(16,klein,3),
       (16,[id4,flip],2),(20,klein,2),(24,klein,2)]
cache={}
for n,H,r in tasks:
    if time.monotonic()-start>236:break
    key=(n,tuple(H))
    if key not in cache:cache[key]=Instance(n,H)
    inst=cache[key]
    prices=np.ones(13)
    for step in range(3):
        left=272-(time.monotonic()-start)
        if left<4:break
        a,ub,lb,nr,sel=inst.solve(r,prices,min(left,20))
        h,v=refit(a)
        print("n/group/slab",n,len(H),r,"step",step,"rows",nr,
              "MILP upper/lower",ub,lb,"exact relative sum",sum(a),
              "best fitted ratio",round(v,10),flush=True)
        if sum(a)<F(1,2):
            print("charges",list(map(str,a)),"squared edges",h.round(7).tolist(),flush=True)
        if v<.5-1e-8:
            print("candidate footprint IDs",sel,flush=True)
            break
        if sum(a)>=F(1,2):break
        p=tau/np.sqrt(Q@h)
        if np.max(abs(p-prices))<1e-6:break
        prices=p
```
