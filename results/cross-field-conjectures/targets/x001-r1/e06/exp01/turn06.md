```python
import os
for key in ("OPENBLAS_NUM_THREADS", "OMP_NUM_THREADS", "MKL_NUM_THREADS"):
    os.environ[key] = "1"

import time
from fractions import Fraction as F
from math import lcm
import numpy as np
from scipy import sparse
from scipy.linalg import qr
from scipy.optimize import linprog
import sympy as sp
from sympy.polys.matrices import DomainMatrix
from sympy.polys.matrices.exceptions import DMNonInvertibleMatrixError

ts = list(map(F, ["1/8","1/4","1/2","3/4","7/8"]))
def hr(t): return (1-t*t)/(1+t*t), 2*t/(1+t*t)
def con(a): return (F(a),F(0),F(0),F(0))
def sc(v,c): return tuple(x*c for x in v)
def add(v,w): return tuple(x+y for x,y in zip(v,w))
def sub(v,w): return add(v,sc(w,-1))
def mul(v,w):
    a=[F(0)]*7
    for i,x in enumerate(v):
        for j,y in enumerate(w): a[i+j]+=x*y
    for j in (6,5,4): a[j-2]+=4*a[j]; a[j-4]-=2*a[j]
    return tuple(a[:4])

X=(0,1,0,0)
cs=[con(1),sc(X,F(1,2))]
for j in range(2,16): cs.append(sub(mul(X,cs[-1]),cs[-2]))
L,U,d0=18,19,10
for _ in range(220):
    m=L+U; L*=2; U*=2; d0*=2
    if m**4-4*m*m*d0*d0+2*d0**4<0: L=m
    else: U=m
lo=[L**j*d0**(3-j) for j in range(4)]
hi=[U**j*d0**(3-j) for j in range(4)]
def sign(v):
    if not any(v): return 0
    x=sum(c*(lo[j] if c>=0 else hi[j]) for j,c in enumerate(v))
    y=sum(c*(hi[j] if c>=0 else lo[j]) for j,c in enumerate(v))
    assert x>0 or y<0
    return 1 if x>0 else -1
xp=np.sqrt(2+np.sqrt(2.))**np.arange(4)
top=(F(0),sc(cs[2],2)); right=(F(1),con(0))
def gap(p): return sub(con(1-p[0]**2),sc(mul(p[1],p[1]),F(1,2)))
def show(p): return (str(p[0]),str(p[1][0]) if not any(p[1][1:]) else tuple(map(str,p[1])))

class Geometry:
    def __init__(self,k):
        self.k=k; q=k//2; self.den=2*k*k
        bits=1<<np.arange(k+q); ids=np.arange(1<<(k+q))
        S=np.column_stack((np.ones(len(ids),int),2*((ids[:,None]&bits)>0)-1))
        def trans(s,d,e):
            j=(d+e*np.arange(k))%k
            eq=s[:,1:1+q]
            return np.column_stack((s[:,0],np.column_stack((eq,-eq))[:,j[:q]],
                                    s[:,1+q:][:,j]))
        can=ids.copy()
        for d in range(k):
            for e in (-1,1): can=np.minimum(can,(trans(S,d,e)[:,1:]>0)@bits)
        def cost(s):
            eq=np.r_[s[1:1+q],-s[1:1+q]]; off=s[1+q:]
            return (sum(off!=np.roll(off,1)),sum(eq!=np.roll(eq,1)),
                    min(sum(eq!=off),sum(eq==off)))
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
        rings=[(F(0),-1)]+[(t,p) for t in ts+[F(1)] for p in (0,1)]
        self.index=[(tb,p,int(i)) for tb,p in rings for i in idx[p]]
        self.D=[]
        for s in reps:
            g=np.array([trans(s[None,:],d,e)[0] for d in range(k) for e in (-1,1)])
            feat={}
            for p in (-1,0,1):
                a,b=np.unique(raw(g,p)[:,idx[p]],axis=0,return_counts=True)
                feat[p]=sparse.csr_matrix((a*b[:,None]).T)
            self.D.append(sparse.block_diag([feat[p] for _,p in rings],format="csr"))
        self.pool=list(range(min(16,len(reps))))

    def coords(self,t):
        k=self.k; q=k//2; h,r=hr(t)
        A=[]; B=[]
        for tb,p,i in self.index:
            z,v=hr(tb); pole=i==0; eq=0<i<=q
            j=0 if pole else i-1 if eq else i-q-1
            A.append(z*(1 if pole else 0 if eq else h))
            B.append(sc(cs[((2*j-p)*(8//k))%16],v*(0 if pole else 1 if eq else r)))
        return A,B

    def solve(self,rhs):
        for _ in range(50):
            pool=self.pool; no=len(pool)
            mats=[self.D[o] for o in pool]
            B=sparse.hstack(mats,format="csr")
            ow=np.repeat(np.arange(no),[m.shape[1] for m in mats])
            P=sparse.csr_matrix(np.column_stack([-np.asarray(m.sum(axis=1)).ravel() for m in mats]))
            H=sparse.hstack((P,2*B),format="csr")
            J=sparse.csr_matrix((np.ones(len(ow),int),(np.arange(len(ow)),ow)),shape=(len(ow),no))
            K=sparse.hstack((-J,sparse.eye(len(ow))),format="csr")
            sol=linprog(np.r_[np.ones(no),np.zeros(len(ow))],
                        A_eq=H,b_eq=rhs,A_ub=K,b_ub=np.zeros(len(ow)),bounds=(0,None),
                        method="highs-ds",options={"time_limit":22,
                        "primal_feasibility_tolerance":1e-9,"dual_feasibility_tolerance":1e-9})
            if not sol.success:
                if sol.status==2 and no<len(self.D):
                    self.pool=sorted(set(pool)|set(range(min(2*no,len(self.D)))))
                    continue
                raise RuntimeError(sol.message)
            y=sol.eqlin.marginals
            viol=np.array([np.abs(m.T@y).sum() for m in self.D])
            new=[int(o) for o in np.argsort(-viol) if viol[o]>1+1e-7 and o not in pool][:6]
            if new: self.pool=sorted(set(pool)|set(new))
            else:
                self.pool=sorted(set(range(min(10,len(self.D))))|
                                 {pool[j] for j in np.flatnonzero(sol.x[:no]>1e-10)})
                return H,ow,sol
        raise RuntimeError("orbit generation stalled")

def dm(a): return DomainMatrix.from_Matrix(sp.Matrix(a.tolist())).to_dense()
def verify(H,ow,res,R,D,score):
    no=len(res.x)-len(ow); p=res.x[:no]; w=res.x[no:]
    for tol in (5e-9,1e-7,1e-10):
        keep=np.flatnonzero(p>tol); live=np.isin(ow,keep)
        full=live & ((p[ow]-w)<=tol)
        free=np.flatnonzero(live & ~full & (w>tol))
        J=sparse.csr_matrix((np.ones(full.sum(),int),(np.flatnonzero(full),ow[full])),
                            shape=(len(ow),no))
        E=sparse.hstack(((H[:,:no]+H[:,no:]@J)[:,keep], H[:,no+free])).toarray()
        d=E.shape[1]
        if d>E.shape[0]: continue
        ii=qr(E.T.astype(float),mode="economic",pivoting=True)[2][:d]
        try: S,sd=dm(E[ii]).solve_den(dm(R[ii]),method="rref")
        except DMNonInvertibleMatrixError: continue
        sd=int(sd)
        V=np.array([[int(z) for z in row] for row in S.to_list()],dtype=object)
        if sd<0: sd=-sd; V=-V
        if not np.array_equal(E.astype(object)@V,sd*R):continue
        if not all(sign(v)>=0 for v in V): continue
        lookup={o:i for i,o in enumerate(keep)}
        if not all(sign(V[lookup[ow[j]]]-v)>=0 for j,v in zip(free,V[len(keep):])): continue
        if tuple(F(int(z),sd*D) for z in V[:len(keep)].sum(axis=0))==score:
            return len(keep),len(free)
    raise ArithmeticError("could not certify local-model weights")

def trace(g,t):
    A,B=g.coords(t)
    todo=[(top,right)]; vertices={top,right}; edges=0; calls=0
    printed=False
    while todo:
        p,q=todo.pop()
        a=sub(p[1],q[1]); b=q[0]-p[0]
        assert sign(a)>0 and b>0
        Z=[sc(add(sc(a,u),sc(v,b)),g.den) for u,v in zip(A,B)]
        D=lcm(*(c.denominator for v in Z for c in v))
        R=np.array([[int(D*c) for c in v] for v in Z],dtype=object)
        rhs=(np.asarray(R,float)@xp)/D
        H,ow,res=g.solve(rhs/max(abs(rhs))*g.den)
        for limit in (10000,100000,1000000):
            M=[F(float(z*g.den)).limit_denominator(limit) for z in res.eqlin.marginals]
            d=lcm(*(z.denominator for z in M))
            if d.bit_length()>53: continue
            ns=[int(z*d) for z in M]
            if len(ns)*g.den*max(map(abs,ns))>=2**62: continue
            nn=np.array(ns,dtype=np.int64)
            beta=F(max(int(np.abs(mat.T@nn).sum()) for mat in g.D),d*g.den)
            if beta==1: break
        else: raise ArithmeticError("no verified rational Bell functional")
        point=(sum(c*x for c,x in zip(M,A)),
               tuple(sum(c*v[j] for c,v in zip(M,B)) for j in range(4)))
        score=add(sc(a,point[0]),sc(point[1],b))
        s=sign(sub(score,add(sc(a,p[0]),sc(p[1],b))))
        assert s>=0
        verify(H,ow,res,R,D,score)
        calls+=1
        if sign(gap(point))<0 or (g.k==8 and point[0]==F(9,17) and not printed):
            print("exact object",g.k,t,show(point),"beta",beta,"squared deficit",
                  tuple(map(str,gap(point))),"nonzero (Bob t,phase,Alice prototype,weight)",
                  [(str(tb),ph,i,str(c)) for (tb,ph,i),c in zip(g.index,M) if c],flush=True)
            printed=True
            if sign(gap(point))<0: raise SystemExit
        if s:
            assert p[0]<point[0]<q[0],(show(p),show(point),show(q))
            vertices.add(point); todo.extend(((point,q),(p,point)))
        else: edges+=1
    V=sorted(vertices)
    assert edges==len(V)-1
    exact_hull=[]
    for z in V:
        while len(exact_hull)>=2:
            p,q=exact_hull[-2:]
            cross=sub(sc(sub(z[1],q[1]),q[0]-p[0]),sc(sub(q[1],p[1]),z[0]-q[0]))
            assert sign(cross)<=0
            if sign(cross)<0: break
            exact_hull.pop()
        exact_hull.append(z)
    V=exact_hull
    best=V[1]
    for v in V[1:-1]:
        assert sign(gap(v))>0
        if sign(sub(gap(v),gap(best)))<0: best=v
    print("CERTIFIED",g.k,t,"support solves",calls,"frontier edges",len(V)-1,
          "CHSH neighbor",show(V[1]),"closest mixed",show(best),
          "deficit",tuple(map(str,gap(best))),flush=True)
    if g.k==8: print("ordered frontier abscissae",[str(p[0]) for p in V],flush=True)

start=time.monotonic()
trace(Geometry(8),F(1,4))
g4=Geometry(4)
for t in (F(1,8),F(3,4),F(7,8)):
    if time.monotonic()-start>258: break
    trace(g4,t)
```
