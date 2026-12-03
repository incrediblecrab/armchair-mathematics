```python
from itertools import combinations
from fractions import Fraction
from math import gcd, lcm
from collections import Counter
import numpy as np
from scipy.optimize import linprog

# Couple two copies of a cycle with a chord. Each copy feeds the head
# of the other, so deleting either head leaves the opposite copy closed.
def matrix(g, S):
    W = set(S)
    rows = []
    for i in S:
        f = g[i] & W
        s = set().union(*(g[j] for j in f)) - f - {i}
        rows.append([int(j in f) - int(j in s) for j in S])
    return np.array(rows, dtype=int)

def integral(raw):
    a = [Fraction(float(t)).limit_denominator(100000) for t in raw]
    h = lcm(*(x.denominator for x in a))
    z = [int(x*h) for x in a]
    k = gcd(*z) or 1
    return tuple(x//k for x in z)

def alt(A):
    m,n=A.shape
    p=linprog(np.ones(n), A_ub=-A, b_ub=-np.ones(m), bounds=(0,None),method="highs")
    if p.success:
        z=integral(p.x)
        assert min(z)>=0 and min(A.astype(object)@z)>0
        return True,z
    assert p.status==2
    p=linprog(np.ones(m),A_ub=A.T,b_ub=np.zeros(n),A_eq=[np.ones(m)],
              b_eq=[1],bounds=(0,None),method="highs")
    assert p.success
    y=integral(p.x)
    assert min(y)>=0 and max(y)>0 and max(np.array(y,dtype=object)@A)<=0
    return False,y

def lost(g,S,k):
    U=tuple(i for i in S if i!=k)
    idx=[S.index(i) for i in U]
    D=matrix(g,U)-matrix(g,S)[np.ix_(idx,idx)]
    assert set(D.flat)<={0,1}
    return [(U[i],U[j]) for i,j in zip(*D.nonzero())]

def run():
    stat=Counter()
    for n in range(5,15):
        for j in range(3,n-1):
            t=j+1
            H=[{(i+1)%n} for i in range(n)]
            H[0].add(j)
            M0=matrix(H,tuple(range(n)))
            s=M0.sum(axis=0)
            assert max(s)<=0 and s[t]==-1
            forced,_=alt(np.delete(M0,t,axis=0))
            if not forced: continue
            other=tuple(i for i in range(n) if i!=t)
            for k in range(2,min(6,n)):
                for P in combinations(other,k):
                    pred=set(P)
                    defect=k-sum(i not in pred and bool(H[i]&pred) for i in range(n))
                    if defect!=1: continue
                    v,d=t,n+t
                    g=[H[i]|({d} if i in pred else set()) for i in range(n)]
                    g += [{n+a for a in H[i]}|({v} if i in pred else set()) for i in range(n)]
                    V=tuple(range(2*n))
                    S=tuple(i for i in V if i!=d)
                    T=tuple(i for i in V if i!=v)
                    M=matrix(g,V)
                    A=matrix(g,S)
                    a=(1,)*n+(0,)*n
                    b=a[n:]+a[:n]
                    r=np.array(a)@M
                    assert (r[d],r[v])==(1,-1) and max(np.array(a)[list(S)]@A)<=0
                    assert max((np.array(a)+np.array(b))@M)<=0
                    stat["pair glues"]+=1
                    # Check the zero-head and zero-opposite-row alternatives
                    # separately. Symmetry supplies both reverse certificates.
                    f,z=alt(np.delete(A,S.index(v),axis=0))
                    if not f: continue
                    assert z[S.index(v)]>0
                    stat["mutual and pair glues"]+=1
                    sep,w=alt(np.column_stack((A,M[list(S),d])))
                    if not sep: continue
                    assert w[-1]>0
                    return stat,dict(out=[sorted(s) for s in g],d=d,v=v,
                        symmetry="swap i and i+n for 0<=i<n",order_G_minus_d=S,
                        force_weights=z,force_gaps=(A@z).tolist(),
                        no_single_weights=w,no_single_gaps=(
                            np.column_stack((A,M[list(S),d]))@w).tolist(),
                        rays=(a,b),residuals=(r.tolist(),(np.array(b)@M).tolist()),
                        losses=(lost(g,V,d),lost(g,S,v),lost(g,V,v),lost(g,T,d)))
            if stat["pair glues"]>12000:
                return stat,None
    return stat,None

stat,example=run()
print(dict(stat))
print("symmetric two-single-deletion certificate:",example)
```
