```python
import os
for k in ("OPENBLAS_NUM_THREADS", "OMP_NUM_THREADS", "MKL_NUM_THREADS"):
    os.environ[k] = "1"
import itertools, math, time, hashlib
import numpy as np
import sympy as sp
from scipy.linalg import qr
from scipy.optimize import linprog
from fractions import Fraction
from collections import Counter

# Test all spanning subgraphs of ALL ten-cell completions whose false-twin
# quotient is W_6 (a hub joined to C5), without identifying twins in the
# actual subgraph. The six weights below are totals of completion classes.
#
# New stationary cut: H_ij=(S_+)_ij/sqrt(w_i*w_j).
# X_ij=w_i*w_j*H_ij^2/p is PSD (Schur product), X1=w, 1'X1=1.
# Hence X-ww' >= 0. For an independent union I of mass s, X(I,I)>=s^2.
# Weighted Cauchy on edges exiting I, using row stationarity, now gives
#       p*s <= (1-s)*sum_{i in I} w_i d_i .
# In particular sqrt(p)<=1-s. Both cuts remain necessary when d_i is
# replaced by the degree in the completion. They do NOT lose strength
# when a completion class has many members with different actual rows.

n=6
A=np.zeros((n,n),dtype=np.int64)
for i in range(5):
    A[i,5]=A[5,i]=A[i,(i+1)%5]=A[(i+1)%5,i]=1
one=np.ones(n,dtype=np.int64)
J=np.ones((n,n),dtype=np.int64)
eye=np.eye(n,dtype=np.int64)
subs=list(itertools.combinations_with_replacement(range(n),3))
pair=list(itertools.combinations_with_replacement(range(n),2))
ci=np.array([i for i,j,k in subs]);cj=np.array([j for i,j,k in subs]);ck=np.array([k for i,j,k in subs])
ijk=np.array([[[subs.index(tuple(sorted((i,j,k)))) for k in range(n)]
               for j in range(n)] for i in range(n)])
bits=np.array([[(t>>i)&1 for i in range(n)] for t in range(1<<n)])
inds=[t for t,z in enumerate(bits) if z@A@z==0]
two={a|b for a in inds for b in inds}
three={a|b for a in two for b in inds}
tri=[q for q in itertools.combinations(range(n),3) if all(A[i,j] for i,j in itertools.combinations(q,2))]
legal=[[t for t in range(64) if not t&1<<i and
        not any(all(t&1<<k for k in q) for q in tri)] for i in range(n)]

# Symbolic row library: linear, quadratic, and (linear*quadratic - cubic)
# homogeneous inequalities valid at a crossing, all in >=0 convention.
lin=[];quad=[];cub=[]
def L(name,v):lin.append((name,np.array(v,dtype=np.int64)))
def Q(name,V):quad.append((name,np.array(V,dtype=np.int64)))
for t in inds[1:]:
    z=bits[t]
    L(("alpha",t),one-3*z)
    cub.append((("independent flux",t),one-z,9*z[:,None]*A,-4*z,J))
    for k in (0,1,2,3,4):
        # Tangents to 4 s/(1-s) at s=k/12.
        Q(("flux tangent",t,k),9*(12-k)**2*z[:,None]*A
          -4*(144*np.outer(z,one)-k*k*J))
for i in range(n):
    for k in (0,2,4):L(("degree",i,k),9*(12-k)**2*A[i]-4*((144-24*k)*one+144*eye[i]))
Q(("density",),27*A-16*J)
for c,col in ((1,set(inds)),(2,two),(3,three)):
    for t in sorted(col):
        if any((t|1<<j) in col for j in range(n) if not t&1<<j):continue
        z=bits[t];Q(("interlace",c,t),9*A*(c-np.outer(z,z))-4*c*J)

# For each anchor triangle all vertices adjacent to two anchors have a
# forced 3-color. Give them simplex vectors. The one defective rim class
# gets independently chosen rational coordinates; use the WORSE of the
# two squares on every optional edge. These cuts certify arbitrary edge
# deletions, not just classwise deletions.
def gram(name,C,D):
    V=C*C+A*np.maximum(0,(C+D)**2-C*C)
    Q(name,9*V-4*D*D*J)
for q in tri:
    nb=A[:,q];good=nb.sum(axis=1)==2;bad=int(np.flatnonzero(~good)[0])
    Z=np.zeros((n,3),dtype=np.int64)
    Z[good]=2*(2-3*nb[good])  # rows are permutations of (4,-2,-2)
    for x in range(-4,5):
        for y in range(-4,5):
            if abs(x+y)>5:continue
            Z[bad]=[x,y,-x-y]
            gram(("anchor",q,bad,x,y),Z@Z.T,36)
    # Include actual signed rewiring cuts, not an assumption that all
    # completion edges occur. Only the defective row is changed. Take
    # d_i=1, b=1/4, so shift= C/36 - sign*T/4, edge increment=5/4.
    Z[bad]=0
    for t in legal[bad]:
        for sg in (-1,1):
            C=Z@Z.T;C[bad]-=9*sg*bits[t]
            D=np.full((n,1),36,dtype=np.int64);D[bad]=45
            V=C*C+A*np.maximum(0,(C+D)**2-C*C)
            Q(("rewire",q,bad,t,sg),9*V-4*36**2*J)
for q in tri:
    for small in (1,3,8):
        v=np.full(n,small,dtype=float);v[list(q)]=16
        s=np.sqrt(v);e,B=np.linalg.eigh(s[:,None]*A*s)
        Z=np.rint(24*(B*np.sqrt(np.maximum(-e,0)))/s[:,None]).astype(np.int64)
        gram(("rounded",q,small,tuple(map(tuple,Z.tolist()))),Z@Z.T,576)
e,B=np.linalg.eigh(A)
Z=np.rint(24*B*np.sqrt(np.maximum(-e,0))).astype(np.int64)
gram(("uniform",tuple(map(tuple,Z.tolist()))),Z@Z.T,576)

# Remove exact duplicates before transforming order cones.
seen=set();qq=[]
for name,H in quad:
    sym=H+H.T;g=int(np.gcd.reduce(abs(sym).ravel())) or 1
    key=(sym//g).tobytes()
    if key not in seen:seen.add(key);qq.append((name,H))
quad=qq
# D5 acts on rim labels, fixing the hub. y0 is the least class weight;
# unlike other successive gaps it is strictly positive in every interior.
group=[tuple((a+s*i)%5 for i in range(5))+(5,) for a in range(5) for s in (-1,1)]
orders=[o for o in itertools.permutations(range(6))
        if o==min(tuple(g[i] for i in o) for g in group)]
assert len(orders)==72
def prod(l,H):
    a=l[:,None,None]*H[None,:,:]
    out=np.zeros(56,dtype=np.int64);np.add.at(out,ijk.ravel(),a.ravel())
    return out
def test(o):
    B=np.zeros((6,6),dtype=np.int64)
    for j,i in enumerate(o):B[i,:j+1]=1
    cols=[];lab=[]
    def add(a,t):
        g=int(np.gcd.reduce(abs(a))) or 1
        a=a//g
        if a.min()>=0:return
        cols.append(a);lab.append(t)
    for idx,(_,l) in enumerate(lin):
        l=l@B
        for i,j in pair:
            a=np.zeros(56,dtype=np.int64)
            for k,v in enumerate(l):a[ijk[k,i,j]]+=v
            add(a,("L",idx,i,j))
    # Multiply each quadratic cut by individual nonnegative gap variables.
    Hs=B.T@np.stack([h for _,h in quad])@B
    for j in range(n):
        U=np.zeros((len(Hs),56),dtype=np.int64)
        for i in range(n):
            for k in range(n):U[:,ijk[i,k,j]]+=Hs[:,i,k]
        for k in np.flatnonzero(U.min(axis=1)<0):add(U[k],("Q",int(k),j))
    for j,(_,l,H,v,K) in enumerate(cub):
        add(prod(l@B,B.T@H@B)+prod(v@B,B.T@K@B),("C",j))
    # Exact certificate sought: nonnegative integer combination of valid
    # cubic polynomials plus nonnegative monomials equals -D*y0^3.
    a=np.column_stack(cols+[u for u in np.eye(56,dtype=np.int64)])
    labels=lab+[("monomial",i) for i in range(56)]
    scale=np.maximum(1,abs(a).max(axis=0))
    target=-np.eye(56,dtype=np.int64)[0]
    r=linprog(np.ones(len(scale)),A_eq=a/scale,b_eq=target,bounds=(0,None),method="highs")
    if not r.success:return ("open",r.status)
    nz=np.flatnonzero(r.x>1e-10)
    m=a[:,nz]
    # Numerical basis discovery only. Solve on integer pivot rows, check
    # every coefficient in all 56 rows and the sign of every multiplier.
    _,_,piv=qr(m.T/scale[nz,None],pivoting=True,mode="economic")
    keep=piv[:len(nz)]
    try:
        K=sp.Matrix(m[keep].tolist()).to_DM().to_field()
        b=sp.Matrix(target[keep].tolist()).to_DM().convert_to(K.domain)
        sol=K.lu_solve(b).to_Matrix()
    except (ValueError, ZeroDivisionError, sp.polys.matrices.exceptions.DMError):
        return ("basis",len(nz))
    den=math.lcm(*(int(v.q) for v in sol))
    z=[int(v*den) for v in sol]
    assert min(z)>=0 and all(sum(v*int(a[i,k]) for v,k in zip(z,nz))==den*int(target[i])
                             for i in range(56))
    cert=[(labels[k],v) for k,v in zip(nz,z) if v]
    return ("cert",den,cert)
print("wheel quotient",len(lin),"linear",len(quad),"quadratic",len(cub),"cubic rows;",
      len(orders),"order cones",flush=True)
start=time.monotonic();counts=Counter();opened=[];archive=[];used=Counter()
for o in orders:
    res=test(o);counts[res[0]]+=1
    if res[0]=="cert":
        _,den,cert=res;archive.append((o,den,cert))
        for t,v in cert:
            if t[0]=="Q":used[quad[t[1]][0][0]]+=1
            elif t[0]=="C":used["independent flux"]+=1
            elif t[0]=="L":used[lin[t[1]][0][0]]+=1
        if len(archive)==1:print("first exact certificate (order,D,rows)",archive[0],flush=True)
    else:opened.append((o,res))
    if sum(counts.values())%12==0:print("processed",sum(counts.values()),dict(counts),flush=True)
    if time.monotonic()-start>250:break
print("exact totals",dict(counts),"unprocessed",len(orders)-sum(counts.values()),
      "open cones",opened,"certificate row types",dict(used),flush=True)
print("integer proof transcript sha256",hashlib.sha256(repr(archive).encode()).hexdigest())
```
