```python
import itertools as it
import numpy as np
from fractions import Fraction as Q
from scipy.optimize import linprog
from math import lcm
from functools import reduce

def solve(N):
    cells = [k for k in it.combinations_with_replacement(range(N),4)
             if N-3 <= sum(k) <= N-1]
    ix = {k:i for i,k in enumerate(cells)}
    n = len(ix)
    old = np.array([1+int(max(k)<N//2) for k in cells])
    ed,mid = {},{}
    for p in range(N):
        for q in range(p,N):
            for d in range(3):
                T=N-p-q-d
                if T<=0: continue
                row=np.zeros(n,dtype=int)
                for k in range(T):
                    row[ix[tuple(sorted((k,T-1-k,p,q)))]]+=1
                ed.setdefault(tuple(row),(p,q,d))
    for B in range(2*N+1):
        for C in range(B,2*N+1,2):
            X=2*N-B-C
            lo,hi=max(0,-X),min(B,C)
            if lo>=hi: continue
            row=np.zeros(n,dtype=int)
            for t in range(lo,hi):
                k=((2*t+1)//4,(2*t+1+2*X)//4,
                   (2*B-2*t-1)//4,(2*C-2*t-1)//4)
                row[ix[tuple(sorted(k))]]+=1
            mid.setdefault(tuple(row),(B,C))
    E=np.array(sorted(ed)); M=np.array(list(mid))
    h=E@old
    r=linprog(np.r_[np.zeros(n),1],A_eq=np.c_[E,np.zeros(len(E))],b_eq=h,
              A_ub=np.c_[M,-np.ones(len(M))],b_ub=np.zeros(len(M)),
              bounds=(0,None),method="highs-ds")
    assert r.success
    def integers(v):
        q=[Q(float(x)).limit_denominator(10**7) for x in v]
        D=reduce(lcm,[t.denominator for t in q],1)
        return D,np.array([int(t*D) for t in q],dtype=object)
    D,v=integers(r.x)
    L=np.max(M@v[:-1])
    assert min(v)>=0 and np.array_equal(E@v[:-1],D*h) and L==v[-1]
    De,e=integers(r.eqlin.marginals)
    Dm,m=integers(-r.ineqlin.marginals)
    G=lcm(De,Dm); e*=G//De; m*=G//Dm
    slack=m@M-e@E
    assert min(m)>=0 and sum(m)==G and min(slack)>=0 and (e@h)*D==G*L
    print("N, optimum/(2N), primal denominator, dual denominator:",
          N,Q(L,2*N*D),D,G)
    if N==16:
        print("edge dual numerators:",[(ed[tuple(row)],w) for row,w in zip(E,e) if w])
        print("midpoint dual numerators:",[(mid[tuple(row)],w) for row,w in zip(M,m) if w])
        print("nonzero dual residual:",[(k,w) for k,w in zip(cells,slack) if w])
        print("primal numerators (lex sorted cell quadruples, followed by max):",v.tolist())
for N in (4,6,8,10,12,14,16,18,20,24):
    solve(N)
```
