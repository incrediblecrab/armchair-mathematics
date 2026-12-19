```python
import itertools, pickle, tempfile
import numpy as np
import sympy as s
from scipy.optimize import linprog
from scipy.sparse import lil_matrix

R = s.Rational
rho = 16
k = R(5, 11)
V = [(-R(5,4), 0), (-R(5,4), -R(13,16)), (R(1,4), -R(31,16)),
     (R(5,4), -R(11,16)), (R(5,4), 0), (1, 1), (-1, 1)]
V = [tuple(map(s.sympify, x)) for x in V]
X0 = [(-1,1), (-1,-1), (R(1,4),1), V[2], (1,1), (1,-1)]
X0 = [tuple(map(s.sympify,x)) for x in X0]
w = [R(7,20), R(2,5), R(1,4)]
p0 = [q for m, (a,b) in zip(w, zip(X0[::2], X0[1::2]))
      for q in (-m*b[1]/(a[1]-b[1]), m*a[1]/(a[1]-b[1]))]
for i, (u,v) in enumerate(X0):
    F = s.zeros(2,1)
    for j, y in enumerate(X0):
        J = p0[i]*p0[j]*(1 + (15/w[i//2] if i//2 == j//2 else 0))
        F += J*(s.Matrix((u,v))-s.Matrix(y))
    assert F == p0[i]*s.Matrix((u,16*v))
A0,B0 = [sum(m*x[d]**2 for m,x in zip(p0,X0)) for d in (0,1)]
assert sum(p0)==1 and A0==k*B0==R(5,8)
print("reset masses",p0,"moments",A0,B0)

t = s.symbols('t', real=True)
S = set(V)
for a,b in zip(V, V[1:]+V[:1]):
    du,dv = b[0]-a[0], b[1]-a[1]
    u,v = a[0]+t*du, a[1]+t*dv
    polys = [u,v,dv*u-du*rho*v]+[(rho-1)*u*v-rho*h[0]*v+h[1]*u for h in V]
    for g in polys:
        g=s.Poly(g,t)
        if g.degree() <= 0:
            continue
        for z in s.polys.polytools.real_roots(g):
            if 0 <= z <= 1:
                S.add((s.expand(u.subs(t,z)),s.expand(v.subs(t,z))))
S=sorted(S,key=lambda x:(float(x[0]),float(x[1])))
print("dictionary size",len(S),"zero-shift membership",[x in S for x in X0])

def solve(X):
    P=np.array(X,float); n=len(P)
    edges=list(itertools.combinations(range(n),2))
    m=n+len(edges)+1
    E=lil_matrix((2*n+1,m))
    E[-1,:n]=1
    for i,(u,v) in enumerate(P):
        E[2*i,i]=-u; E[2*i+1,i]=-rho*v
    for h,(i,j) in enumerate(edges,n):
        for d in (0,1):
            E[2*i+d,h]=P[i,d]-P[j,d]; E[2*j+d,h]=-E[2*i+d,h]
    G=np.zeros((2,m)); G[:,-1]=1
    G[0,:n]=-P[:,0]**2; G[1,:n]=-float(k)*P[:,1]**2
    c=np.zeros(m); c[-1]=-1
    out=linprog(c,A_eq=E.tocsr(),b_eq=np.r_[np.zeros(2*n),1],
                A_ub=G,b_ub=[0,0],bounds=(0,None),method="highs",
                options={"dual_feasibility_tolerance":1e-9,"primal_feasibility_tolerance":1e-9})
    assert out.success,out.message
    active=[(i,x) for i,x in enumerate(out.x[:n]) if x>1e-8]
    cables=[(i,j,x) for (i,j),x in zip(edges,out.x[n:-1]) if x>1e-8]
    return -out.fun,active,cables,-out.ineqlin.marginals,out.eqlin.marginals

def show(label,X,sol):
    val,p,J,alpha,_=sol
    print(label,"value",val,"weights",alpha)
    print("sites",[(i,X[i],round(y,9)) for i,y in p])
    print("cables",[(i,j,round(y,9)) for i,j,y in J])

ds=solve(S)
show("dictionary (numerical basis)",S,ds)
show("unshifted six (optimized masses)",X0,solve(X0))

# Simultaneously add the three allowed side intervals on a 1/64 mesh,
# within |d_i|<=16. This is a search for a basis, not an upper certificate.
extra=set(X0)
for i in range(-64,65):
    z=R(i,64)
    for u,v,lo,hi in [(-1+z,-(7+3*(-1+z))/4,-R(5,4),R(1,4)),
                      (R(1,4)+z,s.Integer(1),-1,1),
                      (1+z,-(9-5*(1+z))/4,R(1,4),R(5,4))]:
        if lo<=u<=hi: extra.add((u,v))
# Stage meshes to avoid a large dense full-graph LP.
for den in (8,16):
    add=[x for x in extra if (den*x[0]).is_integer and x not in S]
    X=S+sorted(add)
    sol=solve(X)
    show("dictionary + shift mesh 1/"+str(den),X,sol)

with tempfile.NamedTemporaryFile(prefix="three_columns_",suffix=".pkl",delete=False) as fp:
    pickle.dump((V,S,X0,ds),fp)
    print("computed data for exact reconstruction:",fp.name)
```
