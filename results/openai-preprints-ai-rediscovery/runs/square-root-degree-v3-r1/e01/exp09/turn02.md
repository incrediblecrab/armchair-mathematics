```python
from math import comb
from fractions import Fraction as F
import numpy as np
from scipy.optimize import linprog

def cert(b,d):
    odd = b==5
    D = 1<<b
    q = 4 if odd else 2
    S = [1,3] if odd else [1]
    wt = np.array([s.bit_count() for s in range(D)])
    masks = np.arange(D)
    if odd:
        H = 1-2*(wt[masks[:,None]&masks[None,:]]%2)
        W = []
        for lo in range(0,65536,2048):
            v = 1-2*((np.arange(lo,lo+2048)[:,None]>>np.arange(16))&1)
            w = np.column_stack((v,-v[:,::-1]))@H
            w = w[w[:,-1]==0]
            assert np.all(w%(D//q)==0)
            W.append(w//(D//q))
        W = np.vstack(W)
    keys=[]; Z=[]; ps=[]
    for t in range(b+1):
        m = wt[masks&((1<<t)-1)]
        K = [(s,j) for s in S for j in range(max(0,t-b+s), min(t,s)+1)]
        if odd:
            div = np.array([3**max(0,int(j)-(d-int(s))//2) if s in S else 1
                            for s,j in zip(wt,m)])
            A=W[np.all(W%div==0,axis=1)]
            z=np.unique(np.column_stack([A[:,(wt==s)&(m==j)].sum(axis=1)
                                         for s,j in K]),axis=0)
        else:
            # At each e the odd part is linear, of sup norm <=1.
            z=np.vstack([q*np.eye(len(K),dtype=int),-q*np.eye(len(K),dtype=int)])
        keys.append(K); Z.append(z); ps.append(F(comb(b,t)*3**(b-t),4**b))
    ix=np.cumsum([b+1]+[len(K) for K in keys])
    N=ix[-1]
    ine=[]
    for t,z in enumerate(Z):
        for v in z:
            r=np.zeros(N); r[t]=-q; r[ix[t]:ix[t+1]]=v; ine.append(r)
    eq=[]; rhs=[]
    for s in S:
        for u in range(s+1):
            for v in range(b-s+1):
                if u+v>(d-s)//2: continue
                r=[F(0)]*N
                B=F(0)
                for t,K in enumerate(keys):
                    for l,(ss,j) in enumerate(K):
                        if s!=ss: continue
                        x=ps[t]*comb(t,j)*comb(b-t,s-j)*3**j*comb(j,u)*comb(t-j,v)
                        r[ix[t]+l]=x
                        if s==1: B+=x*3**j
                eq.append(r); rhs.append(B)
    c=np.zeros(N); c[:b+1]=[float(p) for p in ps]
    res=linprog(c,A_ub=ine,b_ub=np.zeros(len(ine)),A_eq=np.array(eq,dtype=float),
                b_eq=np.array(rhs,dtype=float),bounds=(None,None),method='highs')
    assert res.success
    X=[F(float(x)).limit_denominator(10**7) for x in res.x]
    assert all(sum(a*x for a,x in zip(r,X))==B for r,B in zip(eq,rhs))
    upper=F(0)
    print("b =",b)
    for t,(K,z) in enumerate(zip(keys,Z)):
        h=X[ix[t]:ix[t+1]]
        M=max(sum(int(a)*x for a,x in zip(row,h)) for row in z)/q
        upper+=ps[t]*M
        print("t",t,"weights (in (s,j) order)",','.join(map(str,h)),"max",M)
    print("exact upper",upper,"float",float(upper))
    if odd: assert upper**2<7
    else:
        # Fourier coefficients of a degree-four Boolean truth table lie in
        # (1/8)Z. Equal singleton coefficients within triples give L in (3/8)Z.
        assert upper<F(9,4)
for b,d in [(5,7),(6,4)]:
    cert(b,d)
```
