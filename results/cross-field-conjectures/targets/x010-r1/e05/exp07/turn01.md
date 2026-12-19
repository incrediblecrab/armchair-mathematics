```python
import itertools
import numpy as np
import sympy as sp
from scipy.optimize import linprog

V = [(-2,-2),(0,-1),(1,0),(2,2),(2,4),(-2,1)]
t = sp.symbols("t", real=True)
S = set()
for (a,b),(c,d) in zip(V,V[1:]+V[:1]):
    u,v = a+(c-a)*t,b+(d-b)*t
    polys = [u,v,(d-b)*u-2*(c-a)*v] + [(u-2*h)*v+u*k for h,k in V]
    for T in {sp.S.Zero,sp.S.One} | {
        r for f in polys if sp.expand(f)!=0 for r in sp.solve(f,t)
        if r.is_real and 0<=r<=1
    }:
        S.add((sp.simplify(sp.sympify(u).subs(t,T)),sp.simplify(sp.sympify(v).subs(t,T))))
S = sorted(S,key=lambda q:tuple(map(float,q)))
print("Dictionary:",list(enumerate(S)),flush=True)

def setup(X):
    n=len(X)
    E=list(itertools.combinations(range(n),2))
    M=np.zeros((1+2*n,n+len(E)))
    M[0,:n]=1
    Y=np.array(X,float)
    for i,(u,v) in enumerate(Y):
        M[1+2*i:3+2*i,i]=[-u,-2*v]
    for k,(i,j) in enumerate(E,n):
        M[1+2*i:3+2*i,k]=Y[i]-Y[j]
        M[1+2*j:3+2*j,k]=Y[j]-Y[i]
    H=np.pad((Y**2).T,((0,0),(0,len(E))))
    b=np.zeros(1+2*n); b[0]=1
    return X,E,M,b,H

def opt(D,w,lex=None):
    X,E,M,b,H=D
    w=np.array(w,float)
    r=linprog(-w@H,A_eq=M,b_eq=b,method="highs-ds")
    assert r.success,r.message
    if lex is not None:
        r=linprog(-H[lex],A_eq=np.vstack((M,w@H)),b_eq=np.r_[b,-r.fun],method="highs-ds")
        assert r.success,r.message
    return H@r.x,r.x

def frontier(D):
    L=opt(D,(0,1),0); R=opt(D,(1,0),1)
    def split(L,R):
        a,b=L[0],R[0]
        if np.max(abs(a-b))<1e-8: return [L]
        w=np.array([a[1]-b[1],b[0]-a[0]])
        w=w/w.sum()
        T=opt(D,w)
        if w@(T[0]-a)<1e-8: return [L,R]
        return split(L,T)[:-1]+split(T,R)
    return split(L,R)

def exact_design(D,sol):
    X,E,_,_,_=D
    n=len(X); active=np.flatnonzero(sol>1e-8).tolist()
    nodes=sorted(set([k for k in active if k<n]+[i for k in active if k>=n for i in E[k-n]]))
    M=sp.zeros(1+2*len(nodes),len(active))
    for j,k in enumerate(active):
        if k<n:
            u,v=X[k]; i=1+2*nodes.index(k)
            M[0,j]=1; M[i,j]=-u; M[i+1,j]=-2*v
        else:
            a,b=E[k-n]
            for i,h in [(a,b),(b,a)]:
                q=1+2*nodes.index(i)
                M[q,j]=X[i][0]-X[h][0]; M[q+1,j]=X[i][1]-X[h][1]
    y=sp.zeros(M.rows,1); y[0]=1
    rows=list(M.T.rref(simplify=False)[1])
    assert len(rows)==len(active),("non-basic support",active)
    vals=M[rows,:].inv()*y[rows,:]
    vals=vals.applyfunc(sp.radsimp)
    assert all(sp.simplify(e)==0 for e in M*vals-y) and all(v>0 for v in vals)
    p={k:vals[j] for j,k in enumerate(active) if k<n}
    J={E[k-n]:vals[j] for j,k in enumerate(active) if k>=n}
    mom=tuple(sp.factor(sp.radsimp(sum(v*X[k][i]**2 for k,v in p.items()))) for i in (0,1))
    return mom,p,J

D=setup(S)
F=frontier(D)
P=[]
for _,sol in F:
    m,p,J=exact_design(D,sol); P.append(m)
    print("Exact vertex",m,"p",p,"J",J,flush=True)
X=S+[(sp.Integer(2),sp.Integer(3))]
assert X[-1] not in S
D3=setup(X)
print("z=3 frontier (for discovery):",[list(v) for v,_ in frontier(D3)],flush=True)
Y=np.array(S,float)
G=np.array([np.ones(len(S)),Y[:,0],Y[:,1],Y.prod(axis=1)])
weights=[(0,1),(1,0)]+[(a[1]-b[1],b[0]-a[0]) for a,b in zip(P,P[1:])]
for w in weights:
    C=max(sp.simplify(w[0]*a+w[1]*b) for a,b in P)
    wn=np.array(w,float); wn/=wn.sum()
    r=linprog(-((Y**2)@wn),A_eq=G,b_eq=[1,0,0,0],method="highs")
    n=len(S); X0,E,M,b,H=D
    dual=np.vstack((-M.T,))
    # A full dictionary dual with equal vertical components at the two
    # right endpoints extends by linear interpolation to every (2,z).
    tie=np.zeros(M.shape[0])
    tie[2+2*S.index((2,2))]=1; tie[2+2*S.index((2,4))]=-1
    cert=linprog(b,A_ub=dual,b_ub=-wn@H,A_eq=tie[None,:],b_eq=[0],
                 bounds=(None,None),method="highs")
    print("facet",w,"exact dictionary support",C,
          "normalized moment / tied-dual / design supports",
          -r.fun,cert.fun if cert.success else cert.message,float(C/sum(w)),
          "moment dual",-r.eqlin.marginals,flush=True)
```
