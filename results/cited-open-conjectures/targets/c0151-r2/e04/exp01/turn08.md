```python
import os
for name in ("OPENBLAS_NUM_THREADS", "OMP_NUM_THREADS", "MKL_NUM_THREADS"):
    os.environ[name] = "1"
import itertools, math
from collections import Counter
import networkx as nx
import numpy as np
import sympy as sp
from scipy.optimize import linprog

# Can six-vertex flag squares prove the shared-Gram bound? Use the
# rational rank-two Gram 96G = 48 uu' + zz', z=(5,4,4,-8), i.e. p=5/4.
# All kernels, flag contractions and facial reductions below are integers.
# LP is only a way of discovering coefficients; check any proof exactly.
graphs = [g for g in nx.graph_atlas_g() if len(g)==6 and
          all(len(c)<=3 for c in nx.find_cliques(g))]
N=len(graphs)
perms=np.array(list(itertools.permutations(range(6))))
As=np.array([nx.to_numpy_array(g,dtype=np.int64) for g in graphs])
D=As[:,perms[:,:,None],perms[:,None,:]]
def code(pos):
    s=np.zeros((N,720),dtype=np.int64)
    for h,(i,j) in enumerate(itertools.combinations(pos,2)):
        s+=D[:,:,i,j]<<h
    return s
def flag(k,extra):
    return np.minimum.reduce([code((*range(k),*p)) for p in itertools.permutations(extra)])
def gram_kernel(num,den):
    u=np.array([0,1,-1,0])
    z=np.array([num,den,den,-2*den])
    B=3*den**2*np.outer(u,u)+np.outer(z,z)
    def term(a,b):
        q=2*D[:,:,a,4:6]+D[:,:,b,4:6]
        return 6*den**2*D[:,:,4,5]+B[q[:,:,0],q[:,:,1]]
    return (D[:,:,0,1]*D[:,:,2,3]*(16*den**4-term(0,1)*term(2,3))).sum(1)

# Any exact shared certificate vanishes on complete tripartite graphons.
# Sum their six-vertex distributions to expose the forced kernels of
# flag PSD matrices. This is safe even if it only exposes part of the face.
trip={}
for h,g in enumerate(graphs):
    cg=nx.complement(g)
    parts=list(nx.connected_components(cg))
    if len(parts)<=3 and all(cg.subgraph(v).number_of_edges()==len(v)*(len(v)-1)//2 for v in parts):
        trip[tuple(sorted(map(len,parts)))]=h
mix=np.zeros(N,dtype=np.int64)
for w in [(1,1,1),(2,3,4),(2,3,7),(3,4,5),(2,5,8),(3,5,6),(4,7,9)]:
    for s in itertools.product(range(3),repeat=6):
        sizes=tuple(sorted(Counter(s).values()))
        mix[trip[sizes]]+=math.prod(w[i] for i in s)

def primitive(vec):
    den=math.lcm(*(int(sp.denom(x)) for x in vec))
    v=[int(x*den) for x in vec]
    g=math.gcd(*v) or 1
    return [x//g for x in v]

blocks=[]
for k in range(5):
    e=(6-k)//2
    roots=code(range(k))
    reps=np.minimum.reduce([code(p) for p in itertools.permutations(range(k))])
    f=flag(k,range(k,k+e))
    g=flag(k,range(k+e,k+2*e))
    for typ in np.unique(reps):
        ok=(roots==typ)
        ids=np.unique(f[ok])
        if not len(ids):
            continue
        a,b=np.where(ok)
        r=len(ids)
        entries=(a*r+np.searchsorted(ids,f[a,b]))*r+np.searchsorted(ids,g[a,b])
        M=np.bincount(entries,minlength=N*r*r).reshape(N,r,r)
        assert np.array_equal(M,M.transpose(0,2,1))
        ker=sp.Matrix(np.einsum("i,ijk->jk",mix,M)).nullspace()
        if not ker:
            continue
        Z=np.array([primitive(col) for col in ker],dtype=np.int64).T
        C=Z.T@M@Z
        assert np.all(np.einsum("i,ijk->jk",mix,C)==0)
        blocks.append((k,int(typ),C))
print("six-vertex rows",N,"reduced flag blocks (root size, mask, dimension)",
      [(k,t,C.shape[-1]) for k,t,C in blocks])

# Generate an integer, polyhedral subcone of the flag SOS cone.
# Also permit (9 delta - 4) times a nonnegative induced FOUR-vertex
# density: these columns are valid precisely on the required dense domain.
columns=[]
labels=[]
directions=set()
def add(col,label):
    v=tuple(map(int,col))
    g=math.gcd(*v)
    if not g:
        return
    v=tuple(x//g for x in v)
    if v not in directions:
        directions.add(v)
        columns.append(v)
        labels.append(label)
for idx,(k,typ,C) in enumerate(blocks):
    d=C.shape[-1]
    for size in (1,2,3):
        for inds in itertools.combinations(range(d),size):
            for signs in itertools.product((1,-1),repeat=size-1):
                u=np.zeros(d,dtype=np.int64)
                u[list(inds)]=(1,*signs)
                add((C@u)@u,("square",idx,tuple(u)))
four=np.minimum.reduce([code(p) for p in itertools.permutations(range(4))])
for h in np.unique(four):
    col=((four==h)*(9*D[:,:,4,5]-4)).sum(1)
    if not mix@col:
        add(col,("dense",int(h)))

def solve(rhs):
    M=np.array(columns,dtype=np.int64).T
    scale=np.maximum(1,np.abs(M).max(0))
    rs=max(1,np.max(np.abs(rhs)))
    B=M/scale
    # Maximize the minimum residual. Its dual is a candidate distribution
    # exposing missing square directions, NOT an actual graph.
    A=np.column_stack([B,np.ones(N)])
    sol=linprog(np.r_[np.zeros(M.shape[1]),-1.],A_ub=A,b_ub=rhs/rs,
                bounds=[(0,None)]*M.shape[1]+[(None,None)],method="highs",
                options={"dual_feasibility_tolerance":1e-9,"primal_feasibility_tolerance":1e-9})
    if not sol.success:
        raise RuntimeError(sol.message)
    return sol,M,scale,rs

rhs=gram_kernel(5,4)
assert mix@rhs==0
for step in range(45):
    sol,M,scale,rs=solve(rhs)
    val=sol.x[-1]
    if step==0 or step%8==7 or val>=-1e-9:
        print("iteration",step,"columns",len(columns),"scaled minimum residual",val,flush=True)
    if val>=-1e-9:
        # A basic LP solution has few positive columns. Recover their
        # exact coefficients from linearly independent tight rows.
        ids=np.flatnonzero(sol.x[:-1]>1e-9)
        Ap=M[:,ids]
        tight=np.flatnonzero(np.abs(sol.ineqlin.residual)<1e-8)
        piv=sp.Matrix(Ap[tight].T).rref()[1]
        if len(piv)!=len(ids):
            print("numerical feasibility only; exact support rank",len(piv),"of",len(ids))
            break
        rows=tight[list(piv)]
        from sympy.polys.matrices import DomainMatrix
        L=DomainMatrix.from_Matrix(sp.Matrix(Ap[rows]))
        b=DomainMatrix.from_Matrix(sp.Matrix(rhs[rows]))
        numer,denom=L.solve_den(b)
        x=numer.to_Matrix()
        den=int(denom)
        if den<0:
            den=-den
            x=-x
        slack=den*sp.Matrix(rhs)-sp.Matrix(Ap)*x
        good=min(x)>=0 and min(slack)>=0
        print("exact proof check",good,"support",len(ids),"min numerator",min(x),
              "min residual numerator",min(slack),"denominator digits",len(str(den)))
        if good:
            import hashlib
            payload=repr([(labels[i],str(sp.Rational(v,den))) for i,v in zip(ids,x)])
            print("certificate SHA256",hashlib.sha256(payload.encode()).hexdigest(),
                  "nonzero row residuals",sum(v!=0 for v in slack))
        break
    weights=-sol.ineqlin.marginals
    old=len(columns)
    for idx,(_,_,C) in enumerate(blocks):
        eig,U=np.linalg.eigh(np.einsum("i,ijk->jk",weights,C))
        for j in np.flatnonzero(eig < -2e-8):
            v=U[:,j]/np.max(abs(U[:,j]))
            for s in (3,12,60):
                u=np.rint(s*v).astype(np.int64)
                if ((C@u)@u)@weights < -1e-9:
                    add((C@u)@u,("square",idx,tuple(u)))
    if len(columns)==old:
        print("no further separating square; no proof at this order with these constraints")
        break
```
