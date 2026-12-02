```python
from math import comb, factorial
from fractions import Fraction
from functools import lru_cache
import numpy as np

# Within any one matroid q = |E\F_0| - (r-1) is fixed, so m=q-e
# for a prefix of excess e. Test simultaneous separation at fixed q,
# certifying intervals of q rather than sampling last-block sizes.
def data(r):
    R=r-1
    h=R//2
    groups=[[] for _ in range(5)]
    def rec(k,e,D,T):
        if k==R:
            groups[e].append(T)
            return
        for a in range(1,6-e):
            u=v=0
            U=[0]*a
            V=[0]*a
            for j in range(len(T)):
                w=factorial(a)*comb(j+a-1,a-1)
                u+=w*T[j]
                v+=w*(T[j]+((D[-1]-D[j])<<128))
                U.append(u); V.append(v)
            rec(k+1,e+a-1,U,V)
    for a in range(1,6):
        T=[0]*a+[factorial(a)]
        rec(1,a-1,T,T)
    assert factorial(R+4)<2**128
    out=[]
    for group in groups:
        A=np.array([[[(v>>(128*i))%(1<<128) for i in range(h+1)]
                     for v in T] for T in group],dtype=object)
        out.append((A,A.astype(float)))
    return out

def weights(L,e,a,b):
    if a==b:
        return [[comb(a-e+j-1,j) for j in range(L+1)]]
    # q=(a+b*u)/(1+u) on [a,b], or q=a+u on the infinite tail.
    # Row k is [u^k] of the cleared binomial weights of the T[j].
    W=[[0]*(L+1) for _ in range(L+1)]
    prod=[1]
    for j in range(L+1):
        f=factorial(L)//factorial(j)
        for k,v in enumerate(prod):
            if b is None:
                W[k][j]=v*f
            else:
                for l in range(L-j+1):
                    W[k+l][j]+=v*f*comb(L-j,l)
        A=a-e+j
        B=1 if b is None else b-e+j
        prod=[A*x+B*y for x,y in zip(prod+[0],[0]+prod)]
    return W

def mid(a,b):
    low=a**0.65*b**0.35
    high=a**0.35*b**0.65
    d=1
    while int(low*d)+1>=high*d: d*=2
    return Fraction(int(low*d)+1,d)

def propose(C):
    def roots(c):
        y=np.roots(c[::-1])
        if max(abs(y.imag))>1.e-9 or max(y.real)>=0: return None
        return np.sort(-y.real)
    rr=roots(C[0])
    if rr is None: return
    lo=rr[:-1].copy(); hi=rr[1:].copy()
    h=len(rr)
    for _ in range(100):
        if any(lo>=hi): return
        p=[mid(a,b) for a,b in zip(lo,hi)]
        passed=True
        for i,t in enumerate(p,1):
            v=np.array([(-float(t))**k for k in range(h+1)])
            y=(-1)**i*np.einsum('ij,j->i',C,v)
            if np.min(y)<=0:
                passed=False
                den=np.einsum('ij,j->i',C,abs(v))
                rr=roots(C[np.argmin(y/den)])
                if rr is None: return
                lo=np.maximum(lo,rr[:-1]); hi=np.minimum(hi,rr[1:])
        if passed: return tuple(p)
    raise ArithmeticError("separator proposal did not converge")

for r in range(7,15):
    R=r-1; h=R//2
    G=data(r)
    @lru_cache(maxsize=240)
    def evalT(e,t):
        return G[e][0] @ np.array([(-t.numerator)**i*t.denominator**(h-i)
                                     for i in range(h+1)],dtype=object)
    bins=[]
    def certify(a,b):
        ES=range(min(4,a-2)+1)
        W={e:weights(R+e,e,a,b) for e in ES}
        rows=[]
        for e in ES:
            w=np.array(W[e],float)
            w/=np.max(w,axis=1)[:,None]
            C=(w @ G[e][1]).reshape(-1,h+1)
            rows.append(C/np.max(C,axis=1)[:,None])
        pts=propose(np.concatenate(rows))
        if pts is None: return False
        for e in ES:
            w=np.array(W[e],dtype=object).T
            for i,t in enumerate(pts,1):
                y=evalT(e,t) @ w
                assert (y.min()>0 if i%2==0 else y.max()<0)
        bins.append((a,b,pts))
        return True
    def cover(a,b):
        if certify(a,b): return
        if a==b or a>65536: raise ValueError((r,a,b))
        c=2*a-1 if b is None else min(b-1,max(a,2*a*b//(a+b)))
        cover(a,c); cover(c+1,b)
    for a in range(2,6): cover(a,a)
    cover(6,None)
    print("r",r,"prefixes",comb(r+3,4),"certified bins",[(a,b) for a,b,_ in bins],
          "tail separators",','.join(map(str,bins[-1][2])),flush=True)
    if r==7:
        print("r=7 all separator lists",[(a,b,tuple(map(str,p))) for a,b,p in bins],flush=True)
```
