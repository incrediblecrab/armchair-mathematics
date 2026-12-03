```python
from fractions import Fraction as Q
from math import gcd, lcm
import numpy as np
from scipy.optimize import linprog

# A strongly connected family. Test whether the common double-deletion
# cone can raise the minimum separating price by an unbounded factor
# even though it cannot change the existence of a glue.
def graph(h,k):
    m=2*h+3
    d,v=m+k,m+k+1
    D={2}|set(range(3,m-1,2))
    g=[{(i+1)%m}|({v} if i in (0,1) else set())|
       ({d} if i in D else set()) for i in range(m)]
    g += [{i+1,d} for i in range(m,d-1)]
    g += [{1,d,v},{v},{m}]
    return g,D,d,v

def matrix(g,S):
    A=np.zeros((len(S),len(S)),dtype=np.int64)
    for i,a in enumerate(S):
        f=g[a].intersection(S)
        second=set().union(*(g[j] for j in f))-f-{a}
        A[i]=[int(b in f)-int(b in second) for b in S]
    return A

def check_columns(h,k):
    g,D,d,v=graph(h,k)
    m=2*h+3
    V=tuple(range(v+1))
    U=V[:-2]
    S=U+(v,)
    T=U+(d,)
    assert all(i!=j and i not in g[j] for i in V for j in g[i])
    for i in V:
        seen={i}
        while True:
            new=seen.union(*(g[j] for j in seen))
            if seen==new: break
            seen=new
        assert seen==set(V)
    M=matrix(g,V)
    A,B,N=(matrix(g,W) for W in (S,T,U))
    assert np.array_equal(B[:-1,:-1],N)
    assert not np.any(B[-1,:])
    # Ambient rows, for literal integer identities of linear forms.
    e=np.eye(len(V),dtype=np.int64)
    pred=lambda i:(i-1)%m
    cd=sum((e[i] for i in D),0)-sum((e[pred(i)] for i in D if pred(i) not in D),0)
    cv=e[0]+e[1]-e[m-1]-sum((e[i] for i in D),0)
    tail=sum(e[m:d-1])
    qd=cd+tail+e[d-1]-e[v]
    qv=cv-tail+e[d-1]+e[d]
    assert np.array_equal(M[:,d],qd) and np.array_equal(M[:,v],qv)
    def col(L,W,j,expected):
        assert np.array_equal(L[:,W.index(j)],expected[list(W)]),(h,k,W,j)
    for L,W in ((A,S),(B,T),(N,U)):
        for j in range(m):
            c=e[(j-1)%m]-e[(j-2)%m]
            if j==1: c=c+e[d-1]-e[d-2]
            if j==2: c=c-e[d-1]
            col(L,W,j,c)
        for j in range(m+1,d):
            c=e[j-1]-(e[j-2] if j>m+1 else e[v])
            col(L,W,j,c)
    col(A,S,m,e[v]-e[d-1]-e[0]-e[1])
    col(A,S,v,e[0]+e[1]-e[m-1]+e[d-1]-e[d-2])
    col(B,T,d,cd+tail+e[d-1])
    col(B,T,m,0*e[d])
    col(N,U,m,0*e[d])
    y=e[d-1].copy()
    y[m:d]=1
    y[v]=1
    assert max(y[list(S)]@A)<=0
    # Common rays: forcing the path inequalities in U kills every
    # path coordinate except the last. The cycle column sum is then 0,
    # hence all cycle inequalities are equalities. Solutions are
    # c_1=...=c_(m-1)=u, c_0=u-T, p_k=T, with 0<=T<=u.
    for Tlast in (0,1):
        y=np.zeros(len(V),dtype=np.int64)
        y[:m]=1
        y[0]-=Tlast
        y[d-1]=Tlast
        assert max(y[list(U)]@N)<=0
        assert tuple((y@M)[[d,v]])==(1+Tlast,-h)
    return A,qd[list(S)],qv[list(S)]

def frac(t):
    return Q(float(t)).limit_denominator(1000000)

def endpoint(A,qd,qv):
    # The other single-deletion cone is exactly e_d (no price bound).
    # Get both an attaining ray and a supporting inequality for this one.
    lp=linprog(qv,A_ub=A.T,b_ub=np.zeros(len(A)),
               A_eq=[qd],b_eq=[1],bounds=(0,None),method="highs")
    assert lp.success
    y=[frac(t) for t in lp.x]
    w=[frac(-t) for t in lp.ineqlin.marginals]
    t=-frac(lp.eqlin.marginals[0])
    def ip(a,b): return sum(x*int(z) for x,z in zip(a,b))
    assert min(y)>=0 and min(w)>=0 and all(ip(y,c)<=0 for c in A.T)
    assert ip(y,qd)==1 and ip(y,qv)==-t
    assert all(Q(int(b))+t*int(a)+ip(w,row)>=0 for row,a,b in zip(A,qd,qv))
    den=lcm(*(x.denominator for x in y))
    Y=tuple(int(x*den) for x in y)
    return t,Y

for h in (2,3,4,5,8,12,16,24):
    k=3*h+8
    A,qd,qv=check_columns(h,k)
    t,Y=endpoint(A,qd,qv)
    assert 1<t<2<=h
    print("h",h,"path",k,"order",len(A)+1,
          "exact single-pool lower endpoint",t,"with common cone",h)
    if h==3:
        print("attaining integral single-deletion ray",Y)
```
