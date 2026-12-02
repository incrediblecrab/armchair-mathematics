```python
from math import comb, factorial
from fractions import Fraction
from functools import cache
from collections import Counter
import numpy as np

# Distinguish a failure of mixing from a failure of one profile.
# For fixed prefix let w_j(m)=binom(m+j-1,j). The ratios
# w_j(m)/(j+1) are nondecreasing in j for every REAL m>=2.
# Summation by parts therefore expresses the profile as a nonnegative
# combination of S_k = sum_{j>=k}(j+1)T[j]. Test common separators
# within each prefix, without requiring the same points across prefixes.
B=160
mask=(1<<B)-1

@cache
def factors(a,L):
    return [factorial(a)*comb(j+a-1,a-1) for j in range(L+1)]

@cache
def monomial(L):
    # [u^k] L! w_j(u+2), an alternative positive basis.
    out=np.zeros((L+1,L+1),dtype=object)
    p=[1]
    for j in range(L+1):
        f=factorial(L)//factorial(j)
        for k,v in enumerate(p):
            out[k,j]=v*f
        p=[(j+2)*a+b for a,b in zip(p+[0],[0]+p)]
    return out

@cache
def ev(h,p):
    return tuple((-p.numerator)**i*p.denominator**(h-i) for i in range(h+1))

def mid(a,b):
    if not 0<a<b: return None
    low=a**.65*b**.35; high=a**.35*b**.65
    d=1
    while int(low*d)+1>=high*d: d*=2
    return Fraction(int(low*d)+1,d)

def check(C):
    h=C.shape[1]-1
    assert min(C[:,0])>0 and min(C[:,-1])>0
    def roots(c):
        y=np.roots(np.array(c[::-1],float))
        if max(abs(y.imag))>1.e-8 or max(y.real)>=0: return None
        return np.sort(-y.real)
    lo=np.zeros(h-1); hi=np.full(h-1,np.inf)
    needed=[0,len(C)-1]
    seen=set()
    while needed:
        for j in needed:
            if j in seen: return False
            seen.add(j)
            rr=roots(C[j])
            if rr is None: return False
            lo=np.maximum(lo,rr[:-1]); hi=np.minimum(hi,rr[1:])
        if np.any(lo>=hi): return False
        pts=[mid(a,b) for a,b in zip(lo,hi)]
        M=np.array([[(-1)**j*v for v in ev(h,p)] for j,p in enumerate(pts,1)],
                   dtype=object).T
        Y=C @ M
        if Y.min()>0: return True
        needed=list(dict.fromkeys(int(j) for j in np.nonzero(np.any(Y<=0,axis=1))[0]))
    raise AssertionError("unreachable")

for r in (18,20,21,22,23,24):
    R=r-1; h=R//2
    assert factorial(R+4)*comb(R+6,2)<1<<B
    hist=Counter()
    failed=[]
    def visit(d,e,D,T):
        if len(d)<R:
            for a in range(1,6-e):
                U,V=[0]*a,[0]*a
                u=v=0
                for j,w in enumerate(factors(a,len(T)-1)):
                    u+=w*T[j]
                    v+=w*(T[j]+((D[-1]-D[j])<<B))
                    U.append(u); V.append(v)
                visit(d+(a,),e+a-1,U,V)
            return
        S=[]
        total=0
        for j in range(len(T)-1,-1,-1):
            total+=(j+1)*T[j]
            S.append(total)
        def unpack(words):
            return np.array([[(v>>(B*i))&mask for i in range(h+1)] for v in words],
                            dtype=object)
        if check(unpack(S)):
            hist["suffix"]+=1
        elif check(monomial(len(T)-1) @ unpack(T)):
            hist["monomial"]+=1
        else:
            hist["unresolved"]+=1
            if len(failed)<3: failed.append(d)
    for a in range(1,6):
        T=[0]*a+[factorial(a)]
        visit((a,),a-1,T,T)
    assert sum(hist.values())==comb(r+3,4)
    print("r",r,"individual uniform-in-m separator certificates",dict(hist),
          "first unresolved prefixes",failed,flush=True)
```

