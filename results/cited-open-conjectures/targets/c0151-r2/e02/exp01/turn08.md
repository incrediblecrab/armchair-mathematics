```python
import os
for key in ("OPENBLAS_NUM_THREADS", "OMP_NUM_THREADS", "MKL_NUM_THREADS"):
    os.environ[key] = "1"

import itertools as it
import math
import time
from functools import reduce
from fractions import Fraction
import numpy as np
from scipy.optimize import linprog

# A violation at eight types would have an INTERIOR maximum over normalized
# weights: each proper support is already settled. At such a maximum write
# B=diag(sqrt(p)) A diag(sqrt(p)), f=tr(B_+^2), rho=lambda_max(B).
# Differentiating gives (B_+^2)_ii = p_i*f for every i (Euler's identity).
# Put a=(B_+^2)_ii, b=(B^2)_ii=p_i*d_i. Since B_ii=0, (B_-)_ii =
# (B_+)_ii >= a/rho. The positive spectral projection has diagonal >=
# a/rho^2. Cauchy on the negative spectral subspace therefore gives
# a^2 <= (rho^2-a)(b-a). Since f>=rho^2, this implies
#                 (1-p_i)*d_i >= f > 4/9  for EVERY i.
# Use these necessary conditions together, even for submasks: completion
# only increases each d_i. No monotonicity of f is required.
t = 8
p = list(it.combinations(range(t),2))
I,J = np.triu_indices(t)
D = (I==J)
E = np.eye(t,dtype=np.int64)
core = np.array([[int((i-j)%7 not in (0,1,6)) for j in range(7)]
                 for i in range(7)],dtype=np.int64)
A = np.zeros((t,t),dtype=np.int64)
A[:7,:7] = core
A[:7,7] = A[7,:7] = [(27>>i)&1 for i in range(7)]
edges = [(i,j) for i,j in p if A[i,j]]
tri = [sum(1<<i for i in q) for q in it.combinations(range(t),3)
       if all(A[i,j] for i,j in it.combinations(q,2))]
v = np.array([[(s>>i)&1 for i in range(t)] for s in range(256)],dtype=np.int64)
indep = [not any((s>>i)&(s>>j)&1 for i,j in edges) for s in range(256)]
chi = [0]*256
for s in range(1,256):
    chi[s] = min(1+chi[s^h] for h in range(1,s+1) if s&h==h and indep[h])
def sixg(s):
    if indep[s]: return 0
    return 3 if not any(s&q==q for q in tri) else 4
for s in range(1,255):
    if sixg(s)==4 and s&128:
        assert any(h&s==h and indep[h] and not any((s^h)&q==q for q in tri)
                   for h in range(256))
assert chi[255]==4

forms = {}
def add(F):
    F = np.asarray(F,dtype=np.int64)
    g = reduce(math.gcd,map(int,abs(F).ravel()),0)
    if g:
        F = F//g
        forms.setdefault(F.tobytes(),F)
add(16-27*A)
for i in range(t):
    M = np.outer(1-E[i],A[i])
    add(8-9*(M+M.T))
for h in range(1,128):
    j=255^h
    H,Jj = np.outer(v[h],v[h]),np.outer(v[j],v[j])
    cross=1-H-Jj
    u,z=4-sixg(h)*v[h],4-sixg(j)*v[j]
    add(np.outer(u,z)+np.outer(z,u)-36*A*cross)
    for X in ((36-36//chi[h])*A*H,sixg(h)**2*H):
        for Y in ((36-36//chi[j])*A*Jj,sixg(j)**2*Jj):
            add(16-36*A*cross-X-Y)
for c in it.product(range(4),repeat=t):
    labs=list(dict.fromkeys(u for u in c if u))
    if labs!=list(range(1,len(labs)+1)): continue
    bad=sum(bool(c[i]) and c[i]==c[j] for i,j in edges)
    if bad>1: continue
    h=np.array(c)!=0
    H=np.outer(h,h)
    G=H*(3*np.equal.outer(c,c).astype(np.int64)-1)
    add(4-(3*A+G)**2)
    if not bad:
        F=4-9*A+3*A*H
        P=H*(6*np.equal.outer(c,c).astype(np.int64)-2)
        add(F)
        add(F-P)

forms=np.stack(list(forms.values()))
nmain=len(forms)
tangents=[]
for i in range(t):
    for a,b in ((0,1),(1,8),(1,4),(1,3),(1,2)):
        # Tangent to d_i > 4/(9(1-p_i)) at p_i=a/b; this row
        # must have NEGATIVE inner product with the weights.
        tangents.append(4*b*(b-2*a+b*E[i])-9*(b-a)**2*A[i])
tangents=np.stack(tangents)
# Nonpositive squares enforce some of the PSD constraints on lifted moments.
squares=[]
for i,j in p:
    for a,b in ((1,1),(1,2),(2,1),(1,4),(4,1)):
        z=a*E[i]-b*E[j]
        squares.append((-np.outer(z,z))[I,J])
squares=np.stack(squares)

def primitive(u):
    g=reduce(math.gcd,map(int,u),0)
    return u//g

def certify_mix(val,sel,weights):
    ix=np.flatnonzero(weights>1e-13*weights.max())
    if not len(ix): return False
    s=sel[ix]
    x=weights[ix]/np.maximum(1,np.abs(val[s]).max(axis=1))
    x=x/x.max()
    K=val[s]
    def check(z):
        if not any(z): return False
        if int(abs(K).max())*sum(map(int,z)) < 2**62:
            h=np.array(z,dtype=np.int64)@K
        else:
            h=np.array(z,dtype=object)@K.astype(object)
        return min(h)>=0 and (min(h)>0 or any(i<nmain and k for i,k in zip(s,z)))
    for den in (10**5,10**9,10**13):
        if check(np.rint(den*x).astype(np.int64)): return True
    z=[Fraction(float(u)).limit_denominator(10000) for u in x]
    g=math.lcm(*(u.denominator for u in z))
    return check([int(g*u) for u in z])

def test(R):
    # All entries in R are nonnegative primitive ray coordinates.
    sums=R.sum(axis=1)
    assert int(sums.max())**2 * max(int(abs(forms).max()),int(abs(tangents).max()))*4 < 2**62
    main=((R@forms)@R.T)[:,I,J]
    if np.any((main>=0).all(axis=1)):
        return "single",None
    L=tangents@R.T
    if np.any((L>=0).all(axis=1)):
        return "tangent",None
    # Products of necessary linear inequalities with the NONNEGATIVE
    # cone coordinates are further valid constraints in the lifted LP.
    ext=(L[:,None,I]*E[None,:,J]+L[:,None,J]*E[None,:,I]).reshape(-1,len(I))
    val=np.vstack((main,ext,squares))
    norm=np.maximum(1,np.abs(val).max(axis=1))
    M=val/norm[:,None]
    quality=M.min(axis=1)+0.4*np.minimum(0,M[:,D].min(axis=1))
    sel=np.unique(np.r_[np.argsort(-quality)[:85],
                        np.argmax(M+quality[:,None],axis=0),
                        np.arange(len(val)-len(squares),len(val))])
    y=None
    for attempt in range(14):
        # Minimize the maximum test value on the relaxed simplex of moments.
        P=M[sel]
        res=linprog(np.r_[np.zeros(len(I)),1.],A_ub=np.c_[P,-np.ones(len(P))],
                    b_ub=np.zeros(len(P)),A_eq=np.r_[np.ones(len(I)),0.][None,:],
                    b_eq=[1.],bounds=[(0,None)]*len(I)+[(None,None)],method="highs")
        if not res.success: break
        y=res.x[:-1]
        if res.fun>=-1e-9 and certify_mix(val,sel,-res.ineqlin.marginals):
            return "mixture",None
        viol=M@y-res.fun
        viol[sel]=-np.inf
        pick=np.argsort(-viol)[:30]
        pick=pick[viol[pick]>1e-8]
        if not len(pick): break
        sel=np.unique(np.r_[sel,pick])
    # Heuristic only: split a long pair of rays with large relaxed mass.
    V=R/sums[:,None]
    dist=((V[:,None,:]-V[None,:,:])**2).sum(axis=2)
    if y is not None:
        moment=np.zeros((t,t))
        moment[I,J]=moment[J,I]=y/(2-D.astype(int))
        mass=np.maximum(0,moment.sum(axis=1))*sums
        mass/=max(1e-100,mass.sum())
        dist*=np.sqrt(np.outer(mass+0.07,mass+0.07))
    return None,np.unravel_index(np.argmax(dist),dist.shape)

# Start from one simplex, not an order triangulation: let the necessary
# stationary conditions and the actual relaxation determine the splits.
def run(seconds):
    deadline=time.monotonic()+seconds
    stack=[(E.copy(),0)]
    counts=dict(single=0,tangent=0,mixture=0)
    depth=splits=limited=0
    while stack and time.monotonic()<deadline:
        R,k=stack.pop()
        depth=max(depth,k)
        how,ij=test(R)
        if how:
            counts[how]+=1
            continue
        if k>=33:
            limited+=1
            continue
        i,j=ij
        si,sj=map(int,R[[i,j]].sum(axis=1))
        a,b=max(1,round(sj/min(si,sj))),max(1,round(si/min(si,sj)))
        u=primitive(a*R[i]+b*R[j])
        S,T=R.copy(),R.copy()
        S[i],T[j]=u,u
        stack.extend(((T,k+1),(S,k+1)))
        splits+=1
    print("forms, roots, certified leaf counts, splits, max depth, depth-limited, unvisited:",
          nmain,1,counts,splits,depth,limited,len(stack),flush=True)
    print("whole normalized weight simplex certified:",not stack and not limited,flush=True)
run(220)
```
