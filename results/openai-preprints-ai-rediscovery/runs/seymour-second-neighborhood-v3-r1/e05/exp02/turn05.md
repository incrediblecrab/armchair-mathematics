```python
import itertools as it, time
from fractions import Fraction
from functools import reduce
from math import gcd, lcm
import numpy as np
from scipy.linalg import block_diag
from scipy.optimize import linprog

def signed(A):
    return A - ((A@A > 0) & (A == 0) & ~np.eye(len(A),dtype=bool)).astype(int)

def op(A,h,T):
    I=np.arange(len(A))
    if T is None:
        I=I[I!=h]
        N=signed(A[np.ix_(I,I)])
    else:
        B=A.copy()
        B[list(T),h]=0
        N=signed(B)
    return I,N

def clear(v):
    q=[Fraction(float(x)).limit_denominator(10**6) for x in v]
    d=lcm(*(x.denominator for x in q))
    a=[int(t*d) for t in q]
    g=reduce(gcd,a,0) or 1
    return np.array([t//g for t in a],dtype=object)

def pool(M,ops,separator=False):
    # Rows of L are indexed by (operation, allowed source vertex).
    L=np.column_stack((np.vstack([M[I] for I,N in ops]),
                       block_diag(*(N for I,N in ops))))
    m,n=L.shape
    if separator:
        f=linprog(np.ones(n),A_ub=-L,b_ub=-np.ones(m),bounds=(0,None),method="highs")
        if f.success:
            t=clear(f.x)
            if min(t)>=0 and min(L@t)>0: return t
    else:
        f=linprog(np.zeros(m),A_ub=L.T,b_ub=np.zeros(n),A_eq=np.ones((1,m)),
                  b_eq=[1],bounds=(0,None),method="highs")
        if f.success:
            t=clear(f.x)
            if min(t)>=0 and sum(t)>0 and max(t@L)<=0: return t
    return None

def wrap(A):
    n=len(A)
    B=np.zeros((n+2,n+2),int); B[1:-1,1:-1]=A
    B[0,1:-1]=1; B[1:-1,-1]=1; B[-1,0]=1
    return B

def graph(F):
    A=np.zeros((len(F),len(F)),int)
    for i,ns in enumerate(F): A[i,ns]=1
    return A

def orbit(i):
    return i//3*3+(i+1)%3

F=[[] for _ in range(9)]
for i,S in [(0,[1,3,4,8]),(3,[1,4]),(6,[0,4,5,7])]:
    for k in range(3):
        F[i]=S; i=orbit(i); S=list(map(orbit,S))
named=[graph(F),graph([[j for j in range(10) if (j-i)%11 in {1,3,4,5,9}]
                      for i in range(10)])]
for n in range(3,10):
    for d in range(1,(n-1)//2+1):
        A=graph([[(i+t)%n for t in range(1,d+1)] for i in range(n)])
        named.extend([A,wrap(A),wrap(wrap(A))])

rng=np.random.default_rng(128272)
end=time.monotonic()+240
stats=dict(graphs=0,joint=0,eligible=0,base_fail=0,aug_ok=0)
result=None
while time.monotonic()<end and result is None:
    if named: A=named.pop(0)
    else:
        n=int(rng.integers(5,11)); p=rng.uniform(.48,.99)
        U=np.triu(rng.random((n,n))<p,1); D=U & (rng.random((n,n))<.5)
        A=(D|(U&~D).T).astype(int)
        if rng.random()<.30: A=wrap(A)
    n=len(A); M=signed(A)
    reach=(np.eye(n,dtype=bool)|(A>0))
    for k in range(n): reach|=reach[:,k,None]&reach[k,None,:]
    if not reach.all(): continue
    stats["graphs"]+=1
    cache={}; alone={}
    def operation(h,T):
        t=(h,T)
        if t not in cache: cache[t]=op(A,h,T)
        return cache[t]
    def solo(h,T):
        t=(h,T)
        if t not in alone: alone[t]=pool(M,[operation(h,T)]) is not None
        return alone[t]
    for h in range(n):
        for a,b in it.combinations(map(int,np.flatnonzero(A[:,h])),2):
            ext=np.flatnonzero((M[:,h]==-1)&(A[:,a]!=0)&(A[:,b]!=0)&(A@A[:,h]==2))
            if not len(ext): continue
            stats["joint"]+=1
            base_h=[(h,None),(h,(a,)),(h,(b,))]
            if any(solo(*key) for key in base_h): continue
            stats["eligible"]+=1
            pair=operation(h,(a,b))
            for k in rng.permutation(n):
                if k==h or solo(k,None): continue
                keys=base_h+[(int(k),None)]
                ops=[operation(*key) for key in keys]
                if pool(M,ops) is not None: continue
                stats["base_fail"]+=1
                t=pool(M,[*ops,pair])
                if t is None: continue
                stats["aug_ok"]+=1
                sep=pool(M,ops,True)
                if sep is None: continue
                # Is every singleton at BOTH heads also separated?
                allkeys=[(j,T) for j in (h,int(k))
                         for T in [None,*[(int(i),) for i in np.flatnonzero(A[:,j])]]]
                allops=[operation(*key) for key in allkeys]
                fullsep=pool(M,allops,True)
                rows=np.split(t,np.cumsum([len(I) for I,N in ops]))
                yrows=[]
                for v,(I,N) in zip(rows,[*ops,pair]):
                    y=np.zeros(n,dtype=object); y[I]=v
                    yrows.append((list(y),list(y@M)))
                certkeys=keys if fullsep is None else allkeys
                cert=sep if fullsep is None else fullsep
                sizes=[len(operation(*key)[0]) for key in certkeys]
                result=dict(F=[list(map(int,np.flatnonzero(row))) for row in A],
                            joint_only=list(map(int,ext)),
                            rows=list(zip(keys+[(h,(a,b))],yrows)),
                            separated=certkeys,common_w=list(cert[:n]),
                            local_z=[list(z) for z in np.split(cert[n:],np.cumsum(sizes)[:-1])])
                break
            if result: break
        if result: break
print(stats)
print(result)
```
