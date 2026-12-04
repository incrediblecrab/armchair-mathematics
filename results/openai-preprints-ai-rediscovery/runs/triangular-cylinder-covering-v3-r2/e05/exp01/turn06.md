```python
import itertools as it
import math, time
from collections import defaultdict
from fractions import Fraction as F

import numpy as np
from scipy.optimize import minimize
from scipy.sparse import coo_matrix
from scipy.sparse.csgraph import maximum_flow, breadth_first_order

start = time.monotonic()
rng = np.random.default_rng(763414)
pairs = list(it.combinations(range(4),2))
def orient(w):
    return w if next(x for x in w if x)>0 else tuple(-x for x in w)
W = [orient(tuple(int(k==i)-int(k==j) for k in range(4))) for i,j in pairs]
W += [tuple(1 if k in (0,j) else -1 for k in range(4)) for j in (1,2,3)]
W += [orient(tuple(3 if k==i else -1 for k in range(4))) for i in range(4)]
tau = np.array([sum(max(x,0) for x in w) for w in W])
Q = np.array([[-w[i]*w[j] for i,j in pairs] for w in W])
types = []
for k in (1,2,3):
    verts = [tuple(2*b for b in a) for a in it.product(range(2),repeat=4) if sum(a)==k]
    if k!=2:
        types.append((k,verts))
    else:
        for i,b in it.product(range(4),range(2)):
            types.append((k,[(1,1,1,1)]+[v for v in verts if v[i]==2*b]))

def chart(w):
    if 0 in w:
        i,j = [t for t in range(4) if not w[t]]
        return 2,lambda v:(v[i],v[j])
    if max(map(abs,w))==1:
        i,j = [t for t in range(4) if w[t]==1]
        k,l = [t for t in range(4) if w[t]==-1]
        return 8,lambda v:(v[i]-v[j],v[k]-v[l])
    i,j,k = [t for t in range(4) if abs(w[t])==1]
    return 6,lambda v:(v[i]-v[k],v[j]-v[k])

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
    t,pr=chart(w)
    ps=[hull(map(pr,vs)) for _,vs in types]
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
    return t,pr,pats,weights

tpl=[template(w) for w in W]

def gram(h):
    E=np.zeros((4,4))
    for (i,j),v in zip(pairs,h):E[i,j]=E[j,i]=v
    return (E[0,1:,None]+E[None,0,1:]-E[1:,1:])/2
def fit(a):
    coeff=tau*np.array(list(map(float,a)))
    def f(h):return (coeff/np.sqrt(np.maximum(Q@h,1e-10))).sum()
    def jac(h):return (-.5*coeff/np.maximum(Q@h,1e-10)**1.5)@Q
    r=minimize(f,np.ones(6),jac=jac,method='SLSQP',bounds=[(.0001,1)]*6,
               constraints=[{'type':'ineq','fun':lambda h:np.linalg.eigvalsh(gram(h))-1e-6}],
               options={'ftol':1e-11,'maxiter':120})
    h=r.x if r.success and np.linalg.eigvalsh(gram(r.x))[0]>0 else np.ones(6)
    return h,f(h)

class Mesh:
    def __init__(self,n):
        C=[]; center=[]
        for s,(k,vs) in enumerate(types):
            for m in it.combinations(range(n-k+3),3):
                x,y,z=m
                off=tuple(2*j for j in (x,y-x-1,z-y-1,n-k+2-z))
                C.append((s,off))
                center.append((np.mean(vs,axis=0)+off)/(2*n))
        self.n=n; self.x=np.array(center); self.cell=np.arange(len(C))
        self.L=math.lcm(*[(v/(t*n*n)).denominator for t,_,_,ws in tpl for v in ws])
        pid=[]; cp=[]; dire=[]; fi=[]; at=[]
        nf=0
        for d,(t,pr,pats,weights) in enumerate(tpl):
            lookup={}; inc=defaultdict(list); fids=[]
            for s,m in C:
                x,y=pr(m)
                fp=tuple(sorted((x+i,y+j,h) for i,j,h in pats[s]))
                if fp not in lookup:
                    j=lookup[fp]=nf; nf+=1
                    for atom in fp:inc[atom].append(j)
                fids.append(lookup[fp])
            mass=defaultdict(int)
            ws=[int(v*self.L/(t*n*n)) for v in weights]
            for (_,_,h),fs in inc.items():mass[tuple(fs)]+=ws[h]
            assert sum(mass.values())==self.L
            for fs,c in mass.items():
                fi.extend(fs); at.extend([len(cp)]*len(fs))
                cp.append(c); dire.append(d)
            pid.append(fids)
        self.pid=np.array(pid,dtype=np.int32)
        self.nf=nf; self.fi=np.array(fi); self.at=np.array(at); self.na=len(cp)
        self.cp=np.array(cp);self.da=np.array(dire)
        self.chord=np.array([
            tau[d]*(np.minimum.reduce([self.x[:,i]/v for i,v in enumerate(w) if v>0])+
                    np.minimum.reduce([-self.x[:,i]/v for i,v in enumerate(w) if v<0]))
            for d,w in enumerate(W)])
        self.base=[]
        for i,j in [(0,5),(1,4),(2,3)]:
            p,q=pairs[i]
            self.base.append(np.where(self.x[:,p]+self.x[:,q]>.5,i,j))
        for b in self.base:assert sum(self.charges(b))==self.L//2

    def live(self,b):
        fp=np.zeros(self.nf,dtype=bool);fp[self.pid[b,self.cell]]=True
        active=np.zeros(self.na,dtype=bool);active[self.at[fp[self.fi]]]=True
        return fp,active

    def charges(self,b):
        _,a=self.live(b)
        charges=np.zeros(13,dtype=np.int64)
        np.add.at(charges,self.da[a],self.cp[a])
        return charges

    def proposal(self,S,noise):
        # Entire fibers are cheap when many points along them get the same
        # proposal. Use chord lengths, plus perturbations constant on fibers.
        score=[]
        for d in S:
            w=np.array(W[d]); P=self.x-((self.x@w)/(w@w))[:,None]*w
            v=rng.normal(size=4)
            score.append(self.chord[d]+noise*(rng.normal()*.4+P@v+
                         .35*np.cos((P@rng.normal(size=4))*7+rng.uniform(0,6.28))))
        return np.array(S)[np.argmax(score,axis=0)]

    def fusion(self,b,p,src_axes,price,maxside=False):
        # Each movable cell chooses between its original and proposed label.
        # The two movable palettes must be disjoint; multiple repair axes may
        # be introduced in one cut. All planar union charges are exact.
        src_axes=np.asarray(src_axes,dtype=int)
        move=np.isin(b,src_axes)&(~np.isin(p,src_axes))
        if not move.any():return b
        old=self.pid[b[move],self.cell[move]]
        new=self.pid[p[move],self.cell[move]]
        held=np.zeros(self.nf,bool)
        held[self.pid[b[~move],self.cell[~move]]]=True
        locked=np.zeros(self.na,bool)
        locked[self.at[held[self.fi]]]=True
        oldlive=np.zeros(self.nf,bool);oldlive[old]=True
        newlive=np.zeros(self.nf,bool);newlive[new]=True
        keep=(~locked[self.at])
        eo=oldlive[self.fi]&keep; en=newlive[self.fi]&keep
        fo,ao=self.fi[eo],self.at[eo]
        fn,an=self.fi[en],self.at[en]
        uo,un=np.unique(ao),np.unique(an)
        assert not np.intersect1d(uo,un).size
        cap=self.cp*price[self.da]
        inf=int(cap[uo].sum())+1
        assert inf<2**30
        s=self.nf+self.na; t=s+1
        arcs=np.unique(old.astype(np.int64)*self.nf+new)
        A=np.r_[np.full(len(uo),s),self.nf+ao,arcs//self.nf,fn,self.nf+un]
        B=np.r_[self.nf+uo,fo,arcs%self.nf,self.nf+an,np.full(len(un),t)]
        caps=np.r_[cap[uo],np.full(len(fo)+len(arcs)+len(fn),inf),cap[un]]
        G=coo_matrix((caps,(A,B)),shape=(t+1,t+1)).tocsr()
        f=maximum_flow(G,s,t)
        R=G-f.flow
        R.eliminate_zeros()
        if maxside:
            side=np.ones(t+1,bool)
            side[breadth_first_order(R.T.tocsr(),t,directed=True,return_predecessors=False)]=False
        else:
            side=np.zeros(t+1,bool)
            side[breadth_first_order(R,s,directed=True,return_predecessors=False)]=True
        out=b.copy();sw=self.cell[move][side[new]];out[sw]=p[sw]
        assert self.charges(out)@price==cap[locked].sum()+f.flow_value
        return out

def run(n,seconds):
    M=Mesh(n)
    end=min(start+275,time.monotonic()+seconds)
    one=np.ones(13,dtype=np.int64)
    reg=np.rint(96*tau/np.sqrt(Q@np.ones(6))).astype(np.int64)
    b=M.base[0]
    # Exhaust every subset of exchanges between the equality partition and
    # each single new axis, and between it and each opposite-edge partition.
    r=[]
    for p in [np.full(len(b),d) for d in range(1,5)]+[
              np.full(len(b),d) for d in range(6,13)]+M.base[1:]:
        c=M.fusion(b,p,[0,5],one)
        r.append(F(int(sum(M.charges(c))),M.L))
    print("mesh",n,"cells",len(b),"single-axis and matched-pair exact cut optima",
          list(map(str,r)),flush=True)

    hist={}; bank=[x.copy() for x in M.base]
    bestmix=F(100); bestna=F(100); cuts=0; restarts=0; moves=0; strict=False
    def track(c):
        nonlocal bestmix,bestna,strict
        vals=M.charges(c); cost=F(int(vals.sum()),M.L)
        if vals[6:].sum()>0 and cost<bestna:
            bestna=cost
        if sum(vals>0)>=3 and cost<bestmix:bestmix=cost
        if cost<F(1,2):
            key=tuple(vals.tolist())
            if key not in hist:
                a=[F(int(x),M.L) for x in vals]
                h,v=fit(a);hist[key]=v
                print("relative improvement",n,cost,"charges",list(map(str,a)),
                      "refitted",v,"metric",h.tolist(),flush=True)
                if v<.5-1e-8:
                    print("candidate labels",c.tolist(),flush=True); strict=True
                elif len(bank)<30:bank.append(c.copy())
        return cost
    while time.monotonic()<end and not strict:
        restarts+=1
        if restarts%3:
            b=bank[rng.integers(len(bank))].copy()
        else:
            S=rng.choice(13,size=rng.integers(3,10),replace=False)
            b=M.proposal(S,rng.uniform(.1,.8))
        # Warm starts from tilted prices escape ties in the relative objective.
        # Always finish at the universal lower-envelope prices or fitted prices.
        tilt=np.rint(64*np.exp(rng.uniform(-.75,.65,13))).astype(np.int64)
        phases=[tilt,one]
        if restarts%5==0:phases=[reg,tilt,one]
        for price in phases:
            for sweep in range(2):
                previous=int(M.charges(b)@price)
                labels=np.unique(b)
                for j in range(12):
                    if time.monotonic()>=end or strict:break
                    S=rng.choice(13,size=rng.integers(2,8),replace=False)
                    if j<3:
                        S=np.setdiff1d(np.arange(13),labels)
                        if not len(S):continue
                        S=rng.choice(S,size=min(len(S),rng.integers(2,7)),replace=False)
                    if j in (4,8) and len(bank)>1:
                        p=bank[rng.integers(len(bank))]
                        S=np.unique(p)
                    else:p=M.proposal(S,rng.uniform(.02,1.1))
                    src=np.setdiff1d(np.unique(b),S)
                    if not len(src):continue
                    c=M.fusion(b,p,src,price,maxside=bool(rng.integers(2)))
                    cuts+=1;moves+=int(np.any(c!=b));b=c;track(c)
                for d in rng.permutation(13):
                    if time.monotonic()>=end or strict:break
                    src=np.setdiff1d(np.unique(b),[d])
                    if not len(src):continue
                    p=np.full(len(b),d)
                    c=M.fusion(b,p,src,price,maxside=bool(rng.integers(2)))
                    cuts+=1;moves+=int(np.any(c!=b));b=c;track(c)
                if M.charges(b)@price==previous:break
            if time.monotonic()>=end or strict:break
        if len(bank)<25 and sum(M.charges(b)>0)>=3 and track(b)<F(13,20):
            bank.append(b.copy())
    print("search",n,"restarts/cuts/changes",restarts,cuts,moves,
          "best >=3 axes",bestmix,"best with nonedge",bestna,
          "strict relative charge vectors",len(hist),flush=True)
    return strict

for n,seconds in [(8,48),(12,64),(16,65),(24,68)]:
    if time.monotonic()-start>252 or run(n,seconds):break
```
