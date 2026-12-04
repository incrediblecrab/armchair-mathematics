```python
import os
for key in ("OMP_NUM_THREADS","OPENBLAS_NUM_THREADS","MKL_NUM_THREADS"):
    os.environ[key]="1"
import time
from fractions import Fraction as F
from math import lcm
import numpy as np
from scipy import sparse
from scipy.linalg import qr
from scipy.optimize import linprog
import sympy as sp
from sympy.polys.matrices import DomainMatrix

# Optimize over a small pool of Alice sign orbits; add any missing orbit
# on which the recovered Bell functional is too large. Check both sides
# of each support LP exactly, including the sign of each algebraic weight.
def con(a): return (F(a),F(0),F(0),F(0))
def add(x,y): return tuple(a+b for a,b in zip(x,y))
def sc(x,a): return tuple(b*a for b in x)
def sub(x,y): return add(x,sc(y,-1))
def mul(x,y):
    v=[F(0)]*7
    for i,a in enumerate(x):
        for j,b in enumerate(y): v[i+j]+=a*b
    for j in (6,5,4):
        v[j-2]+=4*v[j];v[j-4]-=2*v[j]
    return tuple(v[:4])
X=(0,1,0,0)
cs=[con(1),sc(X,F(1,2))]
for j in range(2,16): cs.append(sub(mul(X,cs[-1]),cs[-2]))
L,U,base=18,19,10
for _ in range(180):
    m=L+U;L*=2;U*=2;base*=2
    if m**4-4*m*m*base**2+2*base**4<0:L=m
    else:U=m
lo=[L**j*base**(3-j) for j in range(4)]
hi=[U**j*base**(3-j) for j in range(4)]
def sgn(v):
    if all(x==0 for x in v): return 0
    x=sum(c*(lo[j] if c>=0 else hi[j]) for j,c in enumerate(v))
    y=sum(c*(hi[j] if c>=0 else lo[j]) for j,c in enumerate(v))
    assert x>0 or y<0
    return 1 if x>0 else -1
xp=np.sqrt(2+np.sqrt(2.))**np.arange(4)
def val(x):return np.array(x,float)@xp
def hr(t):return (1-t*t)/(1+t*t),2*t/(1+t*t)
ts=[F(1,8),F(1,4),F(1,2),F(3,4),F(7,8)]
middle=[
 [(3969,3734,5525),(15,8,17),(63,16,65),(323,32,325),(1103,64,1105),(4223,128,4225)],
 [(15,8,17),(63,16,65),(287,32,289),(1103,64,1105)],
 [(15,8,17),(63,16,65),(323,32,325)],
 [(1659,1296,2125),(15,8,17),(25911,9504,27625),(63,16,65),(1607,192,1625)],
 [(7299,6048,9605),(15,8,17),(116319,44352,124865),(63,16,65),(7247,896,7345)]]
def hull(i):
    return [(F(0),sc(cs[2],2))]+[(F(x,d),con(F(y,d))) for x,y,d in
                                 [(3,4,5),*middle[i],(1,0,1)]]
def desc(p):return str(p[0]),tuple(map(str,p[1]))

class Geometry:
    def __init__(self,k):
        self.k=k;q=k//2;self.den=2*k*k
        bits=1<<np.arange(k+q)
        ids=np.arange(1<<(k+q))
        S=np.column_stack((np.ones(len(ids),int),2*((ids[:,None]&bits)>0)-1))
        def trans(S,d,e):
            j=(d+e*np.arange(k))%k
            eq=S[:,1:1+q];off=S[:,1+q:]
            return np.column_stack((S[:,0],np.column_stack((eq,-eq))[:,j[:q]],off[:,j]))
        can=ids.copy()
        for d in range(k):
            for e in (-1,1):can=np.minimum(can,(trans(S,d,e)[:,1:]>0)@bits)
        def cost(s):
            eq=np.r_[s[1:1+q],-s[1:1+q]];off=s[1+q:]
            return (sum(off!=np.roll(off,1)),sum(eq!=np.roll(eq,1)),
                    min(sum(off!=eq),sum(off==eq)))
        reps=sorted(S[np.unique(can)],key=cost)
        def raw(s,p):
            if p==-1:
                return np.column_stack((np.full(len(s),k),np.zeros((len(s),q),int),
                                        np.tile(s[:,1+q:].sum(axis=1)[:,None],(1,k))))
            return (k//2)*(s+trans(s,p,-1))
        idx={}
        for p in (-1,0,1):
            R=raw(S,p)
            idx[p]=np.sort(qr(R,mode="economic",pivoting=True)[2][:np.linalg.matrix_rank(R)])
        self.rings=[(F(0),-1)]+[(t,p) for t in ts+[F(1)] for p in (0,1)]
        self.D=[]
        for s in reps:
            g=np.array([trans(s[None,:],d,e)[0] for d in range(k) for e in (-1,1)])
            feat={}
            for p in (-1,0,1):
                a,b=np.unique(raw(g,p)[:,idx[p]],axis=0,return_counts=True)
                feat[p]=(a*b[:,None]).T
            self.D.append(sparse.block_diag([feat[p] for _,p in self.rings],format="csr"))
        self.index=[(tb,p,i) for tb,p in self.rings for i in idx[p]]
        self.pool=list(range(min(12,len(reps))))
    def coords(self,t):
        k=self.k;q=k//2;h,r=hr(t)
        A=[];B=[]
        for tb,p,i in self.index:
            z,v=hr(tb)
            pole=i==0;eq=0<i<=q
            angle=0 if pole else (i-1 if eq else i-q-1)
            A.append(z*(1 if pole else 0 if eq else h))
            B.append(sc(cs[((2*angle-p)*(8//k))%16],v*(0 if pole else 1 if eq else r)))
        return A,B
    def lp(self,rhs):
        for iteration in range(40):
            pool=self.pool;no=len(pool)
            mats=[self.D[o] for o in pool]
            B=sparse.hstack(mats,format="csr")
            ow=np.repeat(np.arange(no),[mat.shape[1] for mat in mats])
            P=sparse.csr_matrix(np.column_stack([-np.asarray(mat.sum(axis=1)).ravel() for mat in mats]))
            H=sparse.hstack((P,2*B),format="csr")
            J=sparse.csr_matrix((np.ones(len(ow),int),(np.arange(len(ow)),ow)),shape=(len(ow),no))
            K=sparse.hstack((-J,sparse.eye(len(ow))),format="csr")
            sol=linprog(np.r_[np.ones(no),np.zeros(len(ow))],A_ub=K,b_ub=np.zeros(len(ow)),
                        A_eq=H,b_eq=rhs,bounds=(0,None),method="highs-ds",
                        options={"time_limit":22,"primal_feasibility_tolerance":1e-9,
                                 "dual_feasibility_tolerance":1e-9})
            if not sol.success:
                if sol.status==2 and len(pool)<len(self.D):
                    self.pool=sorted(set(pool)|set(range(min(2*no,len(self.D)))))
                    continue
                raise RuntimeError(sol.message)
            y=sol.eqlin.marginals
            violations=np.array([np.abs(mat.T@y).sum() for mat in self.D])
            new=[int(o) for o in np.argsort(-violations) if violations[o]>1+1e-7 and o not in pool][:5]
            if new:
                self.pool=sorted(set(pool)|set(new))
            else:
                self.pool=sorted(set(range(min(8,len(self.D))))|
                                 {pool[j] for j in np.flatnonzero(sol.x[:no]>1e-9)})
                return H,ow,sol
        raise RuntimeError("orbit generation stalled")

def dm(x):return DomainMatrix.from_Matrix(sp.Matrix(x.tolist())).to_dense()
def verify(H,ow,res,R,D,score):
    no=len(res.x)-len(ow);p=res.x[:no];w=res.x[no:]
    for tol in (5e-9,1e-7,1e-10):
        keep=np.flatnonzero(p>tol);live=np.isin(ow,keep)
        full=live & ((p[ow]-w)<=tol)
        free=np.flatnonzero(live & ~full & (w>tol))
        J=sparse.csr_matrix((np.ones(full.sum(),int),(np.flatnonzero(full),ow[full])),
                            shape=(len(ow),no))
        E=sparse.hstack(((H[:,:no]+H[:,no:]@J)[:,keep], H[:,no+free])).toarray()
        d=E.shape[1]
        if d>E.shape[0]:continue
        ii=qr(E.T.astype(float),mode="economic",pivoting=True)[2][:d]
        try: S,sd=dm(E[ii]).solve_den(dm(R[ii]),method="rref")
        except Exception as err:
            if "Invertible" in type(err).__name__ or "Shape" in type(err).__name__:continue
            raise
        sd=int(sd)
        V=np.array([[int(z) for z in row] for row in S.to_list()],dtype=object)
        if sd<0:sd=-sd;V=-V
        if not np.array_equal(E.astype(object)@V,sd*R):continue
        if not all(sgn(v)>=0 for v in V):continue
        lookup={o:i for i,o in enumerate(keep)}
        if not all(sgn(V[lookup[ow[j]]]-v)>=0 for j,v in zip(free,V[len(keep):])):continue
        if tuple(F(int(z),sd*D) for z in V[:len(keep)].sum(axis=0))!=score:continue
        return len(keep),len(free)
    return None

def support(g,t,p,q):
    a=sub(p[1],q[1]);b=q[0]-p[0]
    A,B=g.coords(t)
    Z=[sc(add(sc(a,u),sc(v,b)),g.den) for u,v in zip(A,B)]
    D=lcm(*(c.denominator for v in Z for c in v))
    R=np.array([[int(D*c) for c in v] for v in Z],dtype=object)
    H,ow,res=g.lp((np.asarray(R,float)@xp)/D)
    M=[F(float(z*g.den)).limit_denominator(100000) for z in res.eqlin.marginals]
    d=lcm(*(c.denominator for c in M))
    if d.bit_length()>45:raise ArithmeticError("non-small Bell denominators")
    nn=np.array([int(c*d) for c in M],dtype=np.int64)
    assert (len(nn)*g.den)*max(map(abs,map(int,nn)))<2**62
    beta=F(max(int(np.abs(mat.T@nn).sum()) for mat in g.D),d*g.den)
    assert beta==1,beta
    point=(sum(c*x for c,x in zip(M,A)),tuple(sum(c*x[j] for c,x in zip(M,B)) for j in range(4)))
    score=add(sc(a,point[0]),sc(point[1],b))
    cert=verify(H,ow,res,R,D,score)
    print("support",g.k,t,"point",desc(point),"exact model",cert,flush=True)
    return point,sgn(sub(score,add(sc(a,p[0]),sc(p[1],b))))>0,cert

start=time.monotonic()
gs={k:Geometry(k) for k in (8,4)}
# Resolve the edges not already certified, starting at equatorial CHSH.
for k,i,e in [(8,1,0),(8,2,0),(8,1,1),(8,2,1),(8,4,5),(8,4,6),
              (4,1,0),(4,2,0),(4,1,1),(4,2,1)]:
    P=hull(i);stack=[(P[e],P[e+1])]
    while stack:
        if time.monotonic()-start>252:
            print("time budget",flush=True);raise SystemExit
        p,q=stack.pop()
        print("query",k,ts[i],e,desc(p),desc(q),flush=True)
        try:
            point,more,cert=support(gs[k],ts[i],p,q)
        except (RuntimeError,ArithmeticError) as err:
            print("unresolved",err,flush=True);break
        if more:stack.extend([(point,q),(p,point)])
```
