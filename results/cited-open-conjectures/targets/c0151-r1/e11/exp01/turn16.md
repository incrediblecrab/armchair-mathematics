```python
import os
for k in ("OPENBLAS_NUM_THREADS", "OMP_NUM_THREADS", "MKL_NUM_THREADS"):
    os.environ[k] = "1"
from fractions import Fraction as F
from itertools import product
from math import comb, gcd
from functools import reduce
from collections import Counter
import numpy as np
import sympy as sp
import networkx as nx
from scipy.optimize import linprog

# Use the polynomial from the successful exact eight-slot replay.
L = 10**11
c = (-31252446936, 9095441148, 4475213751, -1498053813)
x, s = sp.symbols("x s")
h = sp.Rational(1,16) + (x-3)*sum(sp.Rational(v,L)*x**j for j,v in enumerate(c))
p = sp.Poly(x**2*(1+x)**2*h,x)
g = sp.cancel(((1+x)**2*h-1)/(3-x))
P = [int(L*p.nth(k)) for k in range(9)]
assert all(sp.Rational(a,L)==p.nth(i) for i,a in enumerate(P))
print("10^11 times p, ascending degrees 2..8:", P[2:])

# Single-interval rational SOS, with no subdivisions. For d=deg(f),
# let F(s)=(1+s)^d f((lo+hi*s)/(1+s)). Seek
# F(s) = sum weight * s^parity * U(s)^2, with integral U.
# Clearing the substitution back gives polynomial squares times either
# 1, (x-lo)(hi-x), (x-lo), or (hi-x), with positive rational weights.
def prove_sos(f,lo,hi):
    f=sp.Poly(f,x); d=f.degree()
    Fp=sp.Poly(sum(f.nth(k)*(lo+hi*s)**k*(1+s)**(d-k) for k in range(d+1)),s)
    target=sp.Matrix([Fp.nth(k) for k in range(d+1)])
    D=[]; rays=[]; seen=set()
    def insert(par,v):
        v=np.asarray(v,dtype=np.int64)
        gg=reduce(gcd,map(abs,map(int,v)))
        if gg==0:return
        v=v//gg
        if v[np.flatnonzero(v)[0]]<0:v=-v
        key=(par,tuple(map(int,v)))
        if key in seen:return
        seen.add(key)
        a=np.zeros(d+1,np.int64)
        vv=np.convolve(v,v)
        a[par:par+len(vv)]=vv
        D.append(a);rays.append(key)
    for n in (1,2,4,8,16):
        for par in (0,1):
            order=(d-par)//2+1
            for v in product(range(-n,n+1),repeat=order):
                insert(par,v)
        A=np.array(D).T
        scales=np.maximum(1,np.linalg.norm(A,axis=0))
        tf=np.array(target,dtype=float).ravel()
        # This phase-I problem always has a solution. Infeasibility of
        # a particular integer dictionary is not infeasibility of SOS.
        def fit():
            return linprog(np.r_[1e-8*np.ones(A.shape[1]),np.ones(2*(d+1))],
                       A_eq=np.column_stack([A/scales,np.eye(d+1),-np.eye(d+1)]),
                       b_eq=tf,bounds=(0,None),method="highs-ds",
                       options={"primal_feasibility_tolerance":1e-10,
                                "dual_feasibility_tolerance":1e-10})
        for it in range(70 if n==4 else 1):
            o=fit()
            assert o.success,o.message
            chosen=np.flatnonzero(o.x[:A.shape[1]]>1e-10)
            sub=sp.Matrix(A[:,chosen].tolist())
            if sub.rank()==len(chosen):
                exact=sp.linsolve((sub,target))
                if exact:
                    w=list(next(iter(exact)))
                    if all(z>=0 for z in w):
                        terms=[(rays[i][0],rays[i][1],z) for i,z in zip(chosen,w) if z]
                        assert sp.Poly(sum(z*s**b*sum(t*s**k for k,t in enumerate(v))**2
                                           for b,v,z in terms),s)==Fp
                        print("whole interval",(lo,hi),"degree",d,
                              "SOS terms (parity, integer vector, positive rational weight)")
                        for b,v,z in terms:print(b,v,str(z))
                        # Independently substitute into the ORIGINAL variable.
                        ans=0
                        for b,v,z in terms:
                            m=len(v)-1
                            U=sum(t*(x-lo)**i*(hi-x)**(m-i) for i,t in enumerate(v))
                            ans+=z*(x-lo)**b*(hi-x)**(d-2*m-b)*U**2/(hi-lo)**d
                        assert sp.Poly(ans,x)==f
                        return
            # Price integer directions via small Hankel forms of the dual.
            dual=o.eqlin.marginals
            old=len(D)
            for par in (0,1):
                order=(d-par)//2+1
                H=np.array([[dual[i+j+par] for j in range(order)] for i in range(order)])
                ev,V=np.linalg.eigh(H)
                for j in np.flatnonzero(ev>1e-10):
                    u=V[:,j]/np.max(abs(V[:,j]))
                    for den in (8,16,32,64,128,256,512,1024,4096):
                        insert(par,np.rint(u*den))
            if len(D)==old:break
            A=np.array(D).T;scales=np.maximum(1,np.linalg.norm(A,axis=0))
    print("dictionary search inconclusive; previous Bernstein certificate remains valid")
prove_sos(h,-2,0)
prove_sos(g,0,3)

# Completely independent, literal adjacency-matrix trace check. Enumerate
# every K5-free eight-vertex graph via all allowed extensions of the
# seven-vertex atlas, without using the SDP representative or flag tables.
n_ext=0
hist=Counter()
representatives={}
for G in nx.graph_atlas_g():
    if len(G)!=7:continue
    cs=list(nx.find_cliques(G))
    if max(map(len,cs))>=5:continue
    nb=np.arange(128,dtype=np.int64)
    for C in cs:
        if len(C)==4:
            mask=sum(1<<j for j in C)
            nb=nb[(nb&mask)!=mask]
    A=np.zeros((len(nb),8,8),dtype=np.int64)
    A[:,:7,:7]=nx.to_numpy_array(G,nodelist=range(7),dtype=np.int64)
    A[:,7,:7]=A[:,:7,7]=(nb[:,None]>>np.arange(7))%2
    n_ext+=len(A)
    X=A.copy(); slack=np.full(len(A),9*256*L,dtype=np.int64)
    for k in range(2,9):
        X=X@A
        tr=np.trace(X,axis1=1,axis2=2)
        factor=P[k]*(2**(8-k))
        assert abs(factor)*int(tr.max()) < 2**59
        slack-=factor*tr
    assert min(slack)>=0
    vals,counts=np.unique(slack,return_counts=True)
    hist.update(dict(zip(map(int,vals),map(int,counts))))
    for z in vals[:2]:
        if int(z) not in representatives:
            j=int(np.flatnonzero(slack==z)[0])
            representatives[int(z)]=nx.to_graph6_bytes(nx.from_numpy_array(A[j]),header=False).strip().decode()
assert n_ext==122917 and min(hist)==0
for z in sorted(hist)[:2]:
    print("8-vertex literal trace gap 9-tr p(4A/n):",F(z,256*L),
          "extension count",hist[z],"one graph6",representatives[z])

G=nx.from_graph6_bytes(rb"SnMz[\z|urZszXmvzs]|ELz~ldxn^lu|{")
t=(272,197,759,720,1064,998,1200,768,811,177,215,665,783,794,712,1079,1078,820,941,1029)
w=[a*a for a in t];n=sum(w)
B=nx.to_numpy_array(G,dtype=int).astype(object)*np.array(w,dtype=object)[None,:]
X=np.eye(len(w),dtype=object)
val=F(0)
for k in range(1,9):
    X=X@B
    val+=F(P[k],L)*F(4,n)**k*int(np.trace(X))
assert val<9
print("recorded core n,omega,exact trace gap",n,max(map(len,nx.find_cliques(G))),9-val)
```
