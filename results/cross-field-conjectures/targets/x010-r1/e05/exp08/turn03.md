```python
import itertools as it
import numpy as np
import sympy as s
from scipy.optimize import linprog
from scipy.sparse import csc_matrix

r=16
Q=s.Rational
t=s.Symbol('t')
opt=dict(primal_feasibility_tolerance=1e-10,dual_feasibility_tolerance=1e-10)
def geometry(k):
    z=Q(1,3); w=r*z/(r-2)+Q(k,r*r); b=Q(2,3)
    V=[(-1,-b),(w,-1),(1,-b),(1,b),(z,1),(-1,b)]
    V=[tuple(map(Q,h)) for h in V]
    X=list(V); L=list("abcdef"); order=[]
    for i,((a,b),(c,d)) in enumerate(zip(V,V[1:]+V[:1])):
        u=a+(c-a)*t; v=b+(d-b)*t; group={}
        tests=[("u",u),("v",v),("n",(d-b)*u-r*(c-a)*v)]
        tests += [(L[j],(r-1)*u*v-r*h*v+l*u) for j,(h,l) in enumerate(V)]
        for label,expr in tests:
            f=s.Poly(expr,t)
            if f.degree()<=0: continue
            for y in s.real_roots(f):
                if 0<y<1 and y not in group: group[y]=str(i)+label
        if i==0: group[(z-a)/(c-a)]="Z"
        if i==3: group[(w-a)/(c-a)]="W"
        order.append(i)
        for y in sorted(group,key=float):
            order.append(len(X))
            X.append(tuple(s.expand(q.subs(t,y)) for q in (u,v))); L.append(group[y])
    assert len(set(L))==len(L)
    return X,L,order

def matrices(X):
    xy=np.array(X,float); n=len(X); edges=list(it.combinations(range(n),2))
    E=np.zeros((1+2*n,n+len(edges))); E[0,:n]=1
    for i,(u,v) in enumerate(xy): E[1+2*i:3+2*i,i]=[-u,-r*v]
    for j,(a,b) in enumerate(edges,n):
        delta=xy[a]-xy[b]
        E[1+2*a:3+2*a,j]=delta; E[1+2*b:3+2*b,j]=-delta
    F=np.zeros((2,E.shape[1])); F[:,:n]=(xy**2).T
    return csc_matrix(E),np.eye(1,E.shape[0])[0],F,edges

def support(M,d):
    E,b,F,_=M
    sol=linprog(-d@F,A_eq=E,b_eq=b,method='highs-ds',options=opt)
    assert sol.success,sol.message
    return F@sol.x,sol.x

def normal(p,q):
    d=(q-p)[[1,0]]*[-1,1]
    return d/np.linalg.norm(d)

def discover(M):
    def subdivide(p,q):
        d=normal(p,q); y,_=support(M,d)
        if d@(y-p)<2e-12: return [p,q]
        return subdivide(p,y)[:-1]+subdivide(y,q)
    pts=subdivide(support(M,np.array([0.,1.]))[0],np.array([1.,4/9]))
    if len(pts)>1 and abs(pts[0][1]-pts[1][1])<1e-12: pts.pop(0)
    return pts

def hinge_search(xy,L,order,d,C):
    u,v=xy.T
    for piv in [range(6),order]:
        H=[]; names=[]
        for h in piv:
            i=order.index(h); seq=order[i+1:]+order[:i]
            K=(r-1)*u*v-r*u[h]*v+v[h]*u
            for cut in range(1,len(seq)):
                col=np.zeros(len(u)); col[seq[cut:]]=K[seq[cut:]]
                if np.max(abs(col))>1e-13:
                    H.append(col); names.append((L[h],L[seq[cut]]))
        D=np.column_stack([u,v,u*v,*H])
        res=linprog(np.r_[np.zeros(3),np.ones(len(H))],A_ub=D,
             b_ub=C-d[0]*u*u-d[1]*v*v,bounds=[(None,None)]*3+[(0,None)]*len(H),
             method='highs-ds',options=opt)
        if res.success:
            js=np.flatnonzero(res.x[3:]>1e-9)
            # Identify independent tight rows for the three rigid coefficients and nonzero hinges.
            A=D[:,[0,1,2,*list(3+js)]]; rows=[]; rank=0
            for idx in np.argsort(abs(res.ineqlin.residual)):
                if abs(res.ineqlin.residual[idx])>1e-8: break
                new=np.linalg.matrix_rank(A[rows+[idx]],tol=1e-9)
                if new>rank: rows.append(idx); rank=new
            return [names[j] for j in js],[L[j] for j in rows],A.shape[1]-rank
    return None

for k in [-1,0,1]:
    X,L,order=geometry(k); I=[i for i in range(len(X)) if L[i] not in ('W','Z')]
    SL=[L[i] for i in I]; S=matrices([X[i] for i in I]); T=matrices(X)
    pts=discover(T); normals=[np.array([0.,1.])]+[normal(p,q) for p,q in zip(pts,pts[1:])]+[np.array([1.,0.])]
    print('k',k,'order',' '.join(L[j] for j in order),flush=True)
    for i,p in enumerate(pts):
        q,x=support(S,normals[i]+normals[i+1]); assert np.linalg.norm(q-p)<1e-8
        edges=[':'.join((SL[a],SL[b])) for (a,b),j in zip(S[3],x[len(I):]) if j>1e-10]
        masses=[SL[j] for j in np.flatnonzero(x[:len(I)]>1e-10)]
        print('vertex',i,'masses',','.join(masses),'cables',','.join(edges),
              'upper',hinge_search(np.array(X,float),L,order,normals[i],normals[i]@p),flush=True)
```
