```python
import os
for key in ("OPENBLAS_NUM_THREADS", "OMP_NUM_THREADS", "MKL_NUM_THREADS"):
    os.environ[key] = "1"

import itertools
from fractions import Fraction as F
from math import isqrt, lcm
import numpy as np
from scipy.optimize import linprog

# Strip balanced +/- weights: their gadget has R=0 and is a sum of two
# transposed CHSH blocks. It cannot be necessary for a strict violation.
# In each sampled sign orthant force BOTH exact obstructions:
#   tr(R) <= 2/5, hence internal edge demand - endpoint supply >= 1/5;
#   q'Rq <= -1/32 for a specified integer q.
# Unlike an unconstrained settings LP, neither a balanced pair nor a
# one/two-index vertex can win this search.

Q = 2**43

def sphere(a,b):
    a,b = F(a),F(b)
    h = 1+a*a+b*b
    return ((2-h)/h,2*a/h,2*b/h)

Ws = [sphere(F(1,3),0), sphere(F(1,4),F(1,10)),
      sphere(F(1,12),F(1,24)), sphere(F(1,48),F(1,144))]

def normalize(x):
    n = np.linalg.norm(x,axis=-1,keepdims=True)
    y = np.zeros_like(x)
    y[...,0] = 1
    return np.divide(x,n,out=y,where=n>1e-19)

def rational_row(x):
    i = int(np.argmax(abs(x)))
    j,k = [h for h in range(3) if h!=i]
    g = 2**20
    a,b = [F(round(g*x[h]/(1+abs(x[i]))),g) for h in (j,k)]
    t = sphere(a,b)
    row = [0]*3
    row[i],row[j],row[k] = (1 if x[i]>=0 else -1)*t[0],t[1],t[2]
    assert sum(v*v for v in row)==1
    return tuple(row)

def linbound(x):
    n,d = x.numerator*Q,x.denominator
    return n//d,-((-n)//d)

def sqrtbound(x):
    n,d = x.numerator*Q*Q,x.denominator
    h = isqrt(n//d)
    return h,h+int(h*h*d!=n)

def coefficients(U,V,W,I,J,E):
    X = [tuple(a*b for a,b in zip(u,W)) for u in U]
    Y = [tuple(a*b for a,b in zip(v,W)) for v in V]
    C = [[sum(a*b for a,b in zip(x,v)) for v in V] for x in X]
    bounds = [linbound(C[i][i]) for i in range(len(U))]
    for i,j,e in zip(I,J,E):
        lo,hi = linbound(int(e)*(C[i][j]+C[j][i]))
        for T in (X,Y):
            a,b = sqrtbound(sum((v-int(e)*w)**2 for v,w in zip(T[i],T[j])))
            lo,hi = lo+a,hi+b
        bounds.append((lo//2,(hi+1)//2))
    return np.array(bounds,dtype=np.int64).T

def recover(x):
    f = [F(float(t)).limit_denominator(10**6) for t in x]
    d = lcm(*(v.denominator for v in f))
    assert min(f)>=0 and sum(f)==1
    return np.array([int(t*d) for t in f],dtype=np.int64 if d<2**48 else object),d

def gadget(k,I,J,E,x):
    p,b = x[:k],x[k:]
    R = np.diag(2*p)
    R[I,J] = R[J,I] = E*b
    G = np.zeros((k,len(b)),dtype=x.dtype)
    G[I,np.arange(len(b))] = b
    G[J,np.arange(len(b))] = -E*b
    return np.block([[R,G],[G.T,np.zeros((len(b),len(b)),dtype=x.dtype)]])

def exact_H(M,B,U,V):
    U,V = list(map(rational_row,U)),list(map(rational_row,V))
    H = [[F(0) for _ in range(3)] for _ in range(3)]
    for i,j in zip(*np.nonzero(M)):
        t = F(int(M[i,j]),B)
        for a,b in itertools.product(range(3),repeat=2):
            H[a][b] += t*U[i][a]*V[j][b]
    return U,V,H,sum(v*v for row in H for v in row)

for k in range(5,10):
    D = np.array(list(itertools.product((-1,0,1),repeat=k)),dtype=np.int64)
    D = D[len(D)//2+1:]
    I,J = np.triu_indices(k,1)
    pairrows = np.flatnonzero(np.count_nonzero(D,axis=1)==2)
    T = D[:,I]*D[:,J]
    n = k+len(I)
    best = None
    peak_upper = F(-10)
    attempted = strictbelow = 0
    sizes = set()
    for pat in range(5):
        rng = np.random.default_rng(97061+100*k+pat)
        E = np.where(rng.random(len(I)) < (0,.12,.25,.40,.5)[pat],-1,1)
        E[J<=2] = 1
        q = rng.integers(-2,3,k)
        q[:3] = [2,-1,0]
        A = np.column_stack((D*D,T*E))
        qrow = np.r_[q*q,q[I]*q[J]*E]
        constraints = np.vstack((A,np.r_[np.full(k,-3),np.full(len(I),2)],
                                  -np.ones(n,dtype=int)-32*qrow))
        ids = np.r_[pairrows,len(A),len(A)+1]
        # Feasibility independent of random signs: on indices 0,1,2 use
        # R_ij=(p_i+p_j)/2 with p=(0,1,1)/6. Then q'Rq=-1/6.
        for wi,W in enumerate(Ws):
            w = np.array(W,dtype=float)
            radius = float(max(W[1:]))
            U = normalize(rng.normal(size=(k,3)))
            V = normalize(rng.normal(size=(k,3)))
            if wi>=2 or pat%2:
                U[:,0] = V[:,0] = 1
                U[:,1:] *= radius
                V[:,1:] = U[:,1:] + radius*np.outer(q,[.75,-.4])
                U,V = normalize(U),normalize(V)
            for cycle in range(7):
                Ur,Vr = list(map(rational_row,U[:k])),list(map(rational_row,V[:k]))
                lo,hi = coefficients(Ur,Vr,W,I,J,E)
                c = (lo+hi).astype(float)/(2*Q)-1
                scale = max(abs(c).max(),1e-12)
                while True:
                    res = linprog(-c/scale,A_ub=-constraints[ids],
                                  b_ub=np.zeros(len(ids)),A_eq=np.ones((1,n)),
                                  b_eq=[1],bounds=(0,None),method="highs-ds")
                    if not res.success:
                        raise RuntimeError(res.message)
                    nums,den = recover(res.x)
                    vals = constraints@nums
                    bad = np.flatnonzero(vals<0)
                    if not len(bad):
                        break
                    take = bad[np.argsort(vals[bad])[:40]]
                    if np.all(np.isin(take,ids)):
                        raise ArithmeticError("primal reconstruction failed")
                    ids = np.union1d(ids,take)
                L = F(sum(int(a)*int(b) for a,b in zip(nums,lo)),den*Q)
                mu = np.maximum(0,np.rint(-res.ineqlin.marginals*scale*Q)).astype(np.int64)
                nz = np.flatnonzero(mu)
                # Individual entries of the negativity row can exceed 100.
                assert sum(int(mu[i])*int(abs(constraints[ids[i]]).max()) for i in nz)+max(map(abs,map(int,hi)))<2**62
                bound = F(int(max(hi+constraints[ids[nz]].T@mu[nz])),Q)
                assert L<=bound
                gain = (L-W[0])/(1-W[0])
                peak_upper = max(peak_upper,(bound-W[0])/(1-W[0]))
                attempted += 1
                strictbelow += int(bound<1)
                M = gadget(k,I,J,E,nums)
                B = 2*den
                assert int(q@M[:k,:k]@q)*32<=-B
                edges = np.flatnonzero(nums[k:])
                size = len(set(np.flatnonzero(nums[:k]))|set(I[edges])|set(J[edges]))
                sizes.add(size)
                if best is None or gain>best[0]:
                    best = (gain,(bound-W[0])/(1-W[0]),pat,wi,cycle,size,
                            q.tolist(),E.tolist(),nums.tolist(),den,Ur,Vr)
                if L>1:
                    print("STRICT PROJECTED EXCESS",k,best,flush=True)
                    raise SystemExit
                # Several setting starts for each LP vertex, including its
                # incumbent, an independent rank-three start, and unequal
                # perturbations along the certified negative direction.
                Mf = np.asarray(M,dtype=float)/B
                starts = 6
                Vs = normalize(rng.normal(size=(starts,n,3)))
                Vs[0,:k] = V[:k]
                Vs[0,k:] = normalize((U[I]-E[:,None]*U[J])*w)
                for r in range(2,starts):
                    axis = rng.choice([-1.,1.],k) if r%2 else np.ones(k)
                    Vs[r,:k,0] = axis
                    Vs[r,:k,1:] *= radius
                    Vs[r,:k,1] += radius*q*(.5 if r%2 else -.5)
                    Vs[r,:k] = normalize(Vs[r,:k])
                    delta = axis[I]-E*axis[J]
                    mask = delta!=0
                    Vs[r,k:][mask] = np.sign(delta[mask])[:,None]*[1.,0.,0.]
                for _ in range(140 if wi<2 else 240):
                    Us = normalize((Mf@Vs)*w)
                    Vs = normalize((Mf.T@Us)*w)
                Us = normalize((Mf@Vs)*w)
                Hs = Us.transpose(0,2,1)@(Mf@Vs)
                r = int(np.argmax(Hs.diagonal(axis1=1,axis2=2)@w))
                U,V = Us[r],Vs[r]
                for r0 in np.flatnonzero(np.sum(Hs*Hs,axis=(1,2))>1+1e-11):
                    u,v,h,f2 = exact_H(M,B,Us[r0],Vs[r0])
                    if f2>1:
                        print("STRICT FROBENIUS EXCESS",k,pat,wi,"integer M",M.tolist(),
                              "beta_C",B,"U,V,H/beta_C,Frob^2/beta_C^2",u,v,h,f2,flush=True)
                        raise SystemExit
    g,gu,p,wi,cy,sz,q,e,x,den,_,_ = best
    print("k",k,"exact conditional LP upper<1",strictbelow,"/",attempted,
          "incident core sizes",sorted(sizes),"largest normalized upper",str(peak_upper),
          "best gain bracket",(str(g),str(gu)),"pattern,W,cycle,size",(p,wi,cy,sz),
          "q",q,"edge signs",e,"x numerators",x,"den",den,flush=True)
```
