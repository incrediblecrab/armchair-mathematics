```python
import os
for var in ("OPENBLAS_NUM_THREADS", "OMP_NUM_THREADS", "MKL_NUM_THREADS"):
    os.environ[var] = "1"
from fractions import Fraction as F
from functools import reduce
from itertools import combinations
from math import gcd,lcm
import numpy as np
import networkx as nx
import sympy as sp
from scipy.optimize import linprog,minimize

# Optimize the trace over step graphons supported on explicit K5-free cores.
# For k>=3 the limiting kth moment is tr(Q^k). For k=2 the Bernoulli
# variance contributes 16 sum w_i w_j B_ij(1-B_ij).
rng=np.random.default_rng(4137)
rows={}
def add(a,b,label):
    v=[F(x) for x in [*a,b]]
    d=lcm(*(x.denominator for x in v))
    z=[int(x*d) for x in v]
    g=reduce(gcd,map(abs,z))
    if g: rows.setdefault(tuple(x//g for x in z),label)
def row(M,label):
    add([M[j+5]-M[j+4]-5*M[j+3]-3*M[j+2] for j in range(4)],
        9-(M[4]+2*M[3]+M[2])/16,label)
def exact(B,S,D,label):
    # B_ij/D is the edge probability, S_i/sum S the atom weight.
    B=np.array(B,dtype=object); S=np.array(S,dtype=object)
    n=int(sum(S)); U=B*S[None,:]; X=np.eye(len(S),dtype=object)
    M=[F(len(S))]
    for j in range(1,9):
        X=X@U
        M.append(F(int(np.trace(X)))*(F(4,n*D)**j))
    M[2]+=F(16*int(S@(B*(D-B))@S),n*n*D*D)
    row(M,label)
def colored(parts):
    a=np.repeat(np.arange(len(parts)),parts)
    return (a[:,None]!=a).astype(int)
def center():
    K=list(rows)
    V=np.array([[float(F(z,max(map(abs,k)))) for z in k] for k in K])
    a=linprog([0]*4+[-1],A_ub=np.column_stack((V[:,:4],np.ones(len(K)))),
        b_ub=V[:,4],bounds=[(None,None)]*5,method="highs-ds")
    assert a.success,a.message
    print("center",len(K),a.x,flush=True)
    if a.x[-1]<-1e-10:
        ids=np.flatnonzero(a.ineqlin.marginals < -1e-9)
        S=[K[i] for i in ids]
        N=sp.Matrix([s[:4] for s in S]).T.nullspace()
        assert len(N)==1
        v=N[0]*sp.ilcm(*(t.q for t in N[0]))
        if v[0]<0:v=-v
        T=v.T*sp.Matrix(S)
        assert min(v)>0 and list(T)[:4]==[0]*4 and T[4]<0
        for s,t in zip(S,v):print("CERT",rows[s],s,t)
        print("EXACT SUM",list(T));raise SystemExit
    return a.x[:4]

add([1,3,9,27],-F(1,32),"derivative")
for i in range(-64,96):
    x=F(i,32)
    add([(3-x)*x**j for j in range(4)], F(1,16)-(1/(1+x)**2 if x>=0 else 0),("point",str(x)))
for r in (2,3,4):
    C=colored([1]*r)
    for j in range(1,32):
        exact(C*j,[1]*r,32,("balanced thinning",r,j,32))
    for j in range(1,25):
        exact(C,[8]*(r-1)+[j],1,("multipartite",[8]*(r-1)+[j]))
    for j in (20,100):
        exact(C,[j]*(r-1)+[j+1],1,("multipartite",[j]*(r-1)+[j+1]))
for k in range(1,6):
    t=2**k
    for s in range(t//2,t):
        b=[sum(1-2*((a&x).bit_count()%2) for x in range(s)) for a in range(t)]
        row([F((3**j+3*(-1)**j)*sum(x**j for x in b),t**j) for j in range(9)],
            ("XOR interval",k,s))
record=nx.from_graph6_bytes(rb"SnMz[\z|urZszXmvzs]|ELz~ldxn^lu|{")
R=nx.to_numpy_array(record,dtype=int)
t=(272,197,759,720,1064,998,1200,768,811,177,215,665,783,794,712,1079,1078,820,941,1029)
exact(R,[i*i for i in t],1,"recorded")
cores=[("4x2",colored([2]*4)),("4x3",colored([3]*4)),
       ("4x4",colored([4]*4)),("triples",colored([3]*3)),
       ("coC9",nx.to_numpy_array(nx.complement(nx.cycle_graph(9)),dtype=int)),
       ("record",R)]
# The join of two C5s is also K5-free, as is the join K2+C5.
for name,G in [("2C5",nx.disjoint_union(nx.cycle_graph(5),nx.cycle_graph(5))),
               ("K2C5",nx.disjoint_union(nx.complete_graph(2),nx.cycle_graph(5)))]:
    A=nx.to_numpy_array(G,dtype=int)
    k=len(A)-5;A[:k,k:]=1;A[k:,:k]=1
    cores.append((name,A))
assert all(max(map(len,nx.find_cliques(nx.from_numpy_array(C))))<=4 for _,C in cores)

def coeff(c):
    h=np.convolve(c,[-3.,1.]);h[0]+=1/16
    return np.convolve(h,[0.,0.,1.,2.,1.])
def optimize(C,c,mode):
    n=len(C); I,J=np.nonzero(np.triu(C,1));m=len(I)
    p=coeff(c);p1=np.arange(1,9)*p[1:];h0=p[2]
    B=np.zeros((n,n));poly=np.polynomial.polynomial.polyval
    def fun(z):
        u=z[:n];norm=np.linalg.norm(u)
        if norm<1e-14:return 0.,np.zeros_like(z)
        v=u/norm;w=v*v
        B[I,J]=B[J,I]=z[n:]
        Q=4*v[:,None]*B*v[None,:];e,L=np.linalg.eigh(Q)
        V=B*(1-B);Vw=V@w
        val=poly(e,p).sum()+16*h0*(w@Vw)
        H=(L*poly(e,p1[1:]))@L.T  # p'(Q)/Q
        BW=B*v[None,:]
        gw=16*np.einsum("ij,ij->i",BW@H,BW)+32*h0*Vw
        gu=2*v*(gw-w@gw)/norm
        P=(L*poly(e,p1))@L.T
        gb=8*v[I]*v[J]*P[I,J]+32*h0*w[I]*w[J]*(1-2*z[n:])
        return -val,-np.r_[gu,gb]
    u=rng.uniform(.25,1.25,n) if mode%4 else np.ones(n)
    if mode%5==0:
        a=rng.uniform(.4,.99,m)
    elif mode%5==1:
        a=(rng.random(m)<rng.uniform(.5,.97)).astype(float)
    elif mode%5==2:
        t=rng.integers(0,2,n);a=np.where(t[I]==t[J],1.,rng.uniform(.05,.75))
    elif mode%5==3:
        t=rng.integers(0,3,n);a=np.where(t[I]==t[J],rng.uniform(.05,.75),1.)
    else:a=np.ones(m)
    sol=minimize(fun,np.r_[u,a],jac=True,method="L-BFGS-B",
                 bounds=[(.0001,6.)]*n+[(0.,1.)]*m,
                 options={"maxiter":180,"ftol":2e-13,"gtol":1e-7,"maxcor":10})
    w=sol.x[:n]**2;w/=w.sum()
    return -sol.fun,w,sol.x[n:],I,J

for roundno in range(8):
    c=center();best=(0,None);new=0
    for name,C in cores:
        for j in range(10):
            val,w,a,I,J=optimize(C,c,j)
            if val>best[0]:best=(val,name)
            if val<9.0000005:continue
            # Verify the trace row exactly at rounded rational parameters.
            S=np.rint(w*10000).astype(int)
            D=1000; B=np.zeros_like(C)
            B[I,J]=B[J,I]=np.rint(D*a).astype(int)
            keep=np.flatnonzero(S)
            S=S[keep].tolist();B=B[np.ix_(keep,keep)]
            g=reduce(gcd,map(int,B.flat),D); B//=g;D//=g
            label=("step",name,S,D,B[np.triu_indices(len(S),1)].tolist())
            old=len(rows);exact(B,S,D,label);new+=len(rows)>old
    print("round",roundno,"largest trace",best,"new rows",new,flush=True)
    if not new:break
```
