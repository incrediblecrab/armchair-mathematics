```python
import os
for v in ("OPENBLAS_NUM_THREADS","OMP_NUM_THREADS","MKL_NUM_THREADS"):
    os.environ[v] = "1"
from fractions import Fraction as F
from itertools import combinations
from math import comb
import numpy as np
from scipy.optimize import linprog
import sympy as S

# Each affine row is a necessary nonnegative slack, in the basis from turn 2.
def H(y):
    y = np.asarray(y)[...,None]
    return np.concatenate([np.zeros_like(y)+.04,
                           (4-y)*(y/4)**np.arange(4)], axis=-1)
def P(y):
    y = np.asarray(y)
    return ((y*(1+y))**2)[...,None]*H(y)
h0 = H(0.)
cap = np.array([16.,0,0,0,0])
rows, keys = [], []
def add(key,row,scale=1.):
    keys.append(key)
    rows.append(row/scale)
for i in range(129):
    y = -2.5*i/128
    add(("neg",i),H(y))
    y = 4*i/128
    if i < 128:
        add(("pos",i),((1+y)**2*H(y)-cap/16)/(4-y))
    else:
        add(("pos",i),np.array([-.4,25,25,25,25]))
for k in range(2,6):
    for i in range(129):
        t=i/128; q=1-1/k
        if k==5 and i==128:
            # F'(1) for the trace F: 4 p'(4) - 20 h(0).
            pp=np.array([14.4,-400,-400,-400,-400])
            add(("thin",k,i),4*pp-20*h0)
        else:
            add(("thin",k,i),cap-P(5*q*t)-(k-1)*P(-5*t/k)
                -25*q*t*(1-t)*h0, (1-t) if k==5 else 1.)
# Local part-size perturbation d with sum(d)=0:
# spectral shift of the top eigenvalue = -(4/25)sum(d^2);
# squared first-order shifts in the -1 eigenspace sum to (3/5)sum(d^2).
add(("imbalance",),4/25*np.array([14.4,-400,-400,-400,-400])-.6*H(-1.))

def graphrow(w,C,D):
    # Independent clusters, masses w/sum(w), edge probabilities C/D.
    # tr p on the mean kernel plus the exact limiting variance contribution.
    w=np.asarray(w,dtype=float); w/=w.sum()
    T=np.asarray(C,dtype=float)/D
    rt=np.sqrt(w)
    e=np.linalg.eigvalsh(5*(rt[:,None]*T*rt[None,:]))
    return cap-P(e).sum(axis=0)-25*(w@(T*(1-T))@w)*h0
def gkey(w,C,D):
    return ("graph",tuple(map(int,w)),int(D),tuple(int(a) for a in C[np.triu_indices(len(w),1)]))

def parts(n,k,lo=1):
    if k==1:
        if n>=lo: yield (n,)
    else:
        for i in range(lo,n//k+1):
            for tail in parts(n-i,k-1,i):
                yield (i,)+tail
for k in range(2,6):
    C=np.ones((k,k),int)-np.eye(k,dtype=int)
    for n in range(k,32):
        for w in parts(n,k):
            if k==5 and w[0]==w[-1]: continue
            z=graphrow(w,C,1)
            scale=1 if k!=5 else min(1,np.sum((5*np.array(w)/n-1)**2)
            )
            add(gkey(w,C,1),z,scale)

rng=np.random.default_rng(20261202)
def graphstream(N):
    for j in range(N):
        k=int(rng.integers(2,6)) if j%3==0 else 5
        s=k if j%4 else int(rng.integers(k+1,k+7))
        colors=np.r_[np.arange(k),rng.integers(0,k,s-k)]
        D=30
        C=(colors[:,None]!=colors[None,:]).astype(int)*D
        u,v=np.where(np.triu(C,1)>0)
        choice=rng.choice(len(u),rng.integers(1,len(u)+1),replace=False)
        if j%3:
            deficit=rng.integers(1,D+1,len(choice))
        else:
            deficit=np.full(len(choice),rng.integers(1,D+1))
        C[u[choice],v[choice]]-=deficit
        C[v,u]=C[u,v]
        w=rng.integers(1,31,s)
        if j%7==0: w[:]=1
        yield w,C,D

def lp():
    A=np.array(rows)
    norms=np.maximum(1,np.max(np.abs(A[:,1:]),axis=1)/30)
    R=A/norms[:,None]
    sol=linprog([0,0,0,0,-1],A_ub=np.c_[-R[:,1:],np.ones(len(R))],
                b_ub=R[:,0],bounds=[(None,None)]*5,method="highs")
    assert sol.success,sol.message
    active=np.flatnonzero(-sol.ineqlin.marginals>1.e-9)
    print("LP rows, scaled margin, c:",len(rows),sol.x[-1],sol.x[:4])
    print("support:",[keys[i] for i in active])
    return sol.x,active

def exact(key):
    x=S.symbols("x"); Q=S.Rational
    hs=[Q(1,25)]+[(4-x)*(x/4)**j for j in range(4)]
    typ=key[0]
    if typ=="graph":
        _,w,D,upper=key
        s=len(w); T=S.zeros(s)
        for (i,j),v in zip(combinations(range(s),2),upper):
            T[i,j]=T[j,i]=Q(v,D)
        W=S.diag(*[Q(v,sum(w)) for v in w])
        B=5*T*W
        V=25*sum(W[i,i]*W[j,j]*T[i,j]*(1-T[i,j]) for i in range(s) for j in range(s))
        b=S.eye(s); m=[s]
        for j in range(8):
            b=b*B;m.append(S.trace(b))
    rr=[]
    for j,h in enumerate(hs):
        b=int(j==0); p=S.Poly(x**2*(1+x)**2*h,x)
        if typ=="graph":
            z=16*b-sum(p.nth(i)*m[i] for i in range(2,9))-V*h.subs(x,0)
        elif typ=="neg":
            z=h.subs(x,-Q(5*key[1],256))
        elif typ=="pos":
            z=S.cancel(((1+x)**2*h-b)/(4-x)).subs(x,Q(key[1],32))
        elif typ=="imbalance":
            z=Q(4,25)*p.diff().eval(4)-Q(3,5)*h.subs(x,-1)
        elif typ=="thin":
            _,k,i=key;t=Q(i,128);q=Q(k-1,k)
            if k==5 and t==1:
                z=4*p.diff().eval(4)-20*h.subs(x,0)
            else:
                z=16*b-p.eval(5*q*t)-(k-1)*p.eval(-5*t/k)-25*q*t*(1-t)*h.subs(x,0)
                if k==5:z/=1-t
        rr.append(z)
    return rr
def certify(active):
    rs=[exact(keys[i]) for i in active]
    M=S.Matrix([[1,*r[1:]] for r in rs]).T
    for v in S.linsolve((M,S.Matrix([1,0,0,0,0]))):
        if any(t.free_symbols or t<0 for t in v): continue
        z=sum(a*r[0] for a,r in zip(v,rs))
        if z<0:
            print("EXACT obstruction:",list(v),"weighted constant",z)
            return True
    return False

for cycle in range(5):
    sol,act=lp()
    if sol[-1]<-1.e-8 and certify(act):break
    ranked=[]
    for w,C,D in graphstream(12000):
        r=graphrow(w,C,D)
        val=r@np.r_[1,sol[:4]]
        if val<.12:
            ranked.append((val,gkey(w,C,D),r))
    ranked.sort(key=lambda e:e[0])
    print("random rational graphons: worst slack, number below .12:",
          ranked[0][0] if ranked else "none",len(ranked))
    if not ranked or ranked[0][0]>.005:break
    for _,key,r in ranked[:120]: add(key,r)
print("Local solver libraries:",
      {s:__import__("ctypes.util").util.find_library(s) for s in
       ("sdp","dsdp","csdp","scs","lapack","arpack","nlopt","gsl")})
```
