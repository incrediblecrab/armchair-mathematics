```python
import os
for var in ("OPENBLAS_NUM_THREADS", "OMP_NUM_THREADS", "MKL_NUM_THREADS"):
    os.environ[var] = "1"
from fractions import Fraction as F
from itertools import combinations
import time
import numpy as np
import sympy as S
from scipy.optimize import linprog, minimize

# Optimize the trace over weighted, independently edge-thinned K4-free
# templates. Only add an obstruction after recomputing its row over Q.
start = time.monotonic()
rng = np.random.default_rng(41387)
rows = {}
def add(key, vec):
    v = tuple(map(F, vec))
    if any(v[1:]) or v[0] < 0:
        rows[key] = v

def point(y):
    u = (1+y)**2
    add(('point',y), [u/9-int(y>=0)]+[u*(y-2)*y**j for j in range(4)])

def trace_row(m):
    def B(j): return m[j+2]+2*m[j+3]+m[j+4]
    return [4-B(0)/9]+[2*B(j)-B(j+1) for j in range(4)]

for y in sorted({F(i,d) for d in (1,2,3,4,8,12,24,60)
                 for i in range(-3*d//2,2*d+1) if 2*i>=-3*d}):
    point(y)
add('left slope',[-F(2,3)]+[-9*2**j for j in range(4)])
add('thinning tangent',[F(20,9)-F(1,9)]+[12*2**j+2*int(j==0) for j in range(4)])
add('K2',trace_row([F(3,2)**k*(1+(-1)**k) for k in range(9)]))
for i in range(30,60):
    q=F(i,60)
    for t in (F(0),1-q):
        m=[(2**k+2*(-1)**k)*(q**k+t**k) for k in range(9)]
        m[2]=6*q
        add(('two communities',q,t),trace_row(m))

def solve():
    keys=list(rows)
    D=np.array([[float(z) for z in rows[key]] for key in keys])
    D/=np.maximum(np.abs(D).max(axis=1),1e-9)[:,None]
    # Maximize the slack of the least-slack nontrivial normalized row.
    lp=linprog([0]*4+[-1],A_ub=np.c_[-D[:,1:],np.ones(len(D))],
               b_ub=D[:,0],bounds=[(None,None)]*5,method='highs')
    assert lp.success
    if lp.x[-1]>=-1e-9:
        return lp.x[:4],lp.x[-1]
    ids=np.flatnonzero(-lp.ineqlin.marginals>1e-8)
    T=S.Matrix([[1]*len(ids)]+[[rows[keys[i]][j] for i in ids] for j in range(1,5)])
    vs=list(next(iter(S.linsolve((T,S.Matrix([1,0,0,0,0]))))))
    c=sum(v*rows[keys[i]][0] for i,v in zip(ids,vs))
    assert all(v>0 for v in vs) and c<0
    print('EXACT obstruction for degree 8')
    for i,v in zip(ids,vs):
        print(keys[i], 'multiplier',v)
    print('weighted constant',c)
    return None,None

def exact_graph(w,edges,e):
    # For moments >=3 use the weighted expectation matrix. For moment 2
    # use E_ij rather than E_ij^2: the homomorphism traverses one edge twice.
    r=len(w)
    w=tuple(F(v,sum(w)) for v in w)
    E=S.zeros(r)
    for (i,j),v in zip(edges,e):
        E[i,j]=E[j,i]=S.Rational(v.numerator,v.denominator)
    C=3*E*S.diag(*w)
    T=S.eye(r)
    m=[]
    for k in range(9):
        m.append(F(T.trace()))
        if k<8: T=T*C
    m[2]=18*sum(w[i]*w[j]*v for (i,j),v in zip(edges,e))
    return trace_row(m)

def multi(sizes):
    labels=np.repeat(range(len(sizes)),sizes)
    return [(i,j) for i,j in combinations(range(len(labels)),2) if labels[i]!=labels[j]]

def wheel(k):
    return [(i,k) for i in range(k)]+[(i,i+1) for i in range(k-1)]+[(0,k-1)]

def disjoint(pairs):
    return [(i,j) for i,j in combinations(range(len(pairs)),2) if not set(pairs[i])&set(pairs[j])]

templates=[
    ('T222',6,multi([2,2,2])),
    ('T333',9,multi([3,3,3])),
    ('T441',9,multi([4,4,1])),
    ('W5',6,wheel(5)),
    ('antiC7',7,[(i,j) for i,j in combinations(range(7),2) if j-i not in (1,6)]),
    ('KG8',8,disjoint([(0,1),(0,4),(1,2),(2,3),(2,5),(3,6),(4,5),(5,6)]))]
for _,r,edges in templates:
    assert not any(all(e in set(edges) for e in combinations(q,2)) for q in combinations(range(r),4))

def polynomial(a):
    # Ascending coefficients of f(y)=y^2 H(y).
    base=np.r_[1/9,0.,0.,0.,0.]+np.convolve([-2,1],a)
    return np.r_[0.,0.,np.convolve([1,2,1],base)]

def optimize(name,r,edges,coeff,warm,starts):
    i,j=np.array(edges).T
    ne=len(edges)
    E=np.zeros((r,r))
    deriv=coeff[1:]*np.arange(1,9)
    h0=coeff[2]
    def obj(z):
        w=z[:r]; e=z[r:]
        E[i,j]=E[j,i]=e
        s=np.sqrt(np.maximum(0,w))
        B=3*s[:,None]*E*s
        y,U=np.linalg.eigh(B)
        dust=E*(1-E)
        f=np.polynomial.polynomial.polyval(y,coeff)
        # f'(y)/y is a polynomial; the gradient extends through zero masses.
        h=np.polynomial.polynomial.polyval(y,deriv[1:])
        L=(E*s)@U
        gw=9*((L*L)@h)+18*h0*(dust@w)
        K=(U*(y*h))@U.T
        ge=6*s[i]*s[j]*K[i,j]+18*h0*w[i]*w[j]*(1-2*e)
        return -(f.sum()+9*h0*w@dust@w),-np.r_[gw,ge]
    cons={'type':'eq','fun':lambda z:z[:r].sum()-1,'jac':lambda z:np.r_[np.ones(r),np.zeros(ne)]}
    seeds=list(warm)
    for k in range(starts):
        w=rng.dirichlet(np.full(r,[1.,4.,14.][k%3]))
        if name.startswith('T') and k%3==0:
            w=np.full(r,1./r)
        e=rng.uniform(.25,1,ne) if k%2==0 else rng.choice([.05,.55,.8,1.],ne)
        seeds.append(np.r_[w,e])
    found=[]
    for z in seeds:
        res=minimize(obj,z,jac=True,method='SLSQP',constraints=cons,
                     bounds=[(0,1)]*(r+ne),options={'maxiter':95,'ftol':3e-11})
        if abs(sum(res.x[:r])-1)>1e-6: continue
        val=-obj(res.x)[0]
        if val>4.000002 and all(abs(val-v)>1e-7 for v,_ in found):
            found.append((val,res.x))
    return sorted(found,key=lambda z:-z[0])[:3]

warm={}
for rnd in range(12):
    a,slack=solve()
    if a is None: break
    print('round',rnd,'rows',len(rows),'normalized slack',slack,'parameters',a,flush=True)
    coef=polynomial(a)
    new=0
    for name,r,edges in templates:
        if time.monotonic()-start>235: break
        found=optimize(name,r,edges,coef,warm.get(name,[]),9 if rnd==0 else 6)
        warm[name]=[z for _,z in found]
        for val,z in found:
            w=tuple(np.maximum(0,np.rint(2000*z[:r])).astype(int).tolist())
            e=tuple(F(float(v)).limit_denominator(250) for v in z[r:])
            row=exact_graph(w,edges,e)
            gap=float(row[0])+np.dot(a,list(map(float,row[1:])))
            if gap < -1e-7:
                key=(name,w,tuple(map(str,e)))
                if key not in rows:
                    add(key,row)
                    new+=1
                print('  exact row from',name,'numerical trace',round(4-gap,8),flush=True)
    # Check extrema between grid points, then impose nearby rational points.
    hc=coef[2:]
    for rt in np.polynomial.polynomial.polyroots(hc[1:]*np.arange(1,len(hc))):
        if abs(rt.imag)>1e-8 or not -1.5<rt.real<2: continue
        y=F(float(rt.real)).limit_denominator(2000)
        if np.polynomial.polynomial.polyval(float(y),hc)<int(y>=0)-1e-8:
            point(y); new+=1
    if new==0 or time.monotonic()-start>235:
        a,slack=solve()
        if a is not None: print('remaining feasible:',a,'slack',slack)
        break
```
