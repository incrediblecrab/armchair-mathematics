```python
from itertools import product
from math import comb, prod, lcm, gcd
from fractions import Fraction as Q
from functools import lru_cache
from collections import Counter
import sympy as sp
import numpy as np

def nested_row(n,a,b):
    I=Counter()
    I[a,b]+=1
    I[2,b]+=comb(b,2)-comb(a,2)
    I[a,a+1]+=n-b
    I[2,a+1]+=a*(n-b)
    I[2,3]+=3*(comb(n,3)-comb(b,3)-(n-b)*comb(a,2))
    return {k:v for k,v in I.items() if v}

@lru_cache(None)
def interpolation(d):
    return sp.Matrix([[t**i for i in range(d+1)] for t in range(d+1)]).inv()

def nested_gamma(n,a,b):
    r=n-4
    d=(r-1)//2
    cap=(a,b-a,n-b)
    def dr(i,j,k):
        return min(r,i+j+k,n-a-2+i,n-b-1+i+j)
    fs={}
    for s in product(*(range(c+1) for c in cap)):
        i,j,k=s
        v=dr(i,j,k)
        if ((i==cap[0] or dr(i+1,j,k)>v) and
            (j==cap[1] or dr(i,j+1,k)>v) and
            (k==cap[2] or dr(i,j,k+1)>v)):
            fs[s]=v
    # In each labeled representative, count ALL subflats of each type.
    hv=[[1,1] for t in range(d+1)]
    for t,h in enumerate(hv):
        for g in range(2,r+1):
            h.append(h[-1]-t*h[-2])
    D={}
    for (i,j,k),v in sorted(fs.items(),key=lambda z:z[1]):
        if not v:
            D[i,j,k]=[1]*(d+1)
            continue
        top=int(v==r)
        acc=[0]*(d+1)
        for u,w in product(range(i+1),range(j+1)):
            m0=comb(i,u)*comb(j,w)
            for z in range(k+1):
                key=(u,w,z)
                if key not in D: continue
                gap=v-fs[key]-top
                m=m0*comb(k,z)
                arr=D[key]
                for t in range(d+1):
                    acc[t]+=m*arr[t]*hv[t][gap]
        if top:
            g=interpolation(d)*sp.Matrix([(-1)**(r+1)*v for v in acc])
            assert all(y.is_Integer for y in g)
            return tuple(map(int,g))
        D[i,j,k]=[-y for y in acc]
    raise AssertionError("missing dual top")

def make_map(n):
    W={}
    for a in range(2,n-1):
        for b in range(a+1,n):
            row=nested_row(n,a,b)
            g=nested_gamma(n,a,b)
            assert all(k in W or k==(a,b) for k in row)
            W[a,b]=tuple(Q(y-sum(v*W[k][i] for k,v in row.items() if k in W),
                             row[a,b]) for i,y in enumerate(g))
    den=lcm(*(x.denominator for v in W.values() for x in v))
    return den,{k:tuple(int(x*den) for x in v) for k,v in W.items()}

def parts(m,start=1):
    if not m:
        yield ()
    for k in range(start,m+1):
        for tail in parts(m-k,k):
            yield (k,)+tail

def line_cone(n,W):
    # The planes through a fixed a-point line partition its complement
    # into nonempty classes of sizes b-a. Rank four requires >=2 classes.
    for a in range(2,n-1):
        for p in parts(n-a):
            if len(p)<2: continue
            yield (a,p),tuple(map(sum,zip(*(W[a,a+k] for k in p))))

def at(g,t):
    v=0
    for c in reversed(g): v=v*t+c
    return v

def dyadic_between(lo,hi):
    for k in range(48):
        m=int(np.floor(lo*2**k))+1
        if m/2**k<hi: return Q(m,2**k)
    return Q.from_float((lo+hi)/2)

def test_cone(n,den,W):
    C=list(line_cone(n,W))
    d=(n-5)//2
    intervals=[[-np.inf,0.] for _ in range(d-1)]
    for (a,p),g in C:
        if min(g)<=0:
            return ("nonpositive generator coefficient",len(C),a,p,
                    tuple(str(Q(y,den)) for y in g))
        rr=np.roots(np.array(g[::-1],dtype=float)/max(g))
        if max(abs(rr.imag))>1.e-7 or max(rr.real)>=0:
            return ("generator not numerically negative-real",len(C),a,p,
                    tuple(str(Q(y,den)) for y in g))
        rr=sorted(rr.real)
        for j in range(d-1):
            intervals[j][0]=max(intervals[j][0],rr[j])
            intervals[j][1]=min(intervals[j][1],rr[j+1])
    if any(lo>=hi for lo,hi in intervals):
        return ("no common generator separators",len(C),intervals)
    sep=[dyadic_between(lo,hi) for lo,hi in intervals]
    margins=[min(Q((-1)**(d-1-j)*at(g,t),den) for _,g in C)
             for j,t in enumerate(sep)]
    assert min(margins)>0
    return ("ALL simple rank-4 duals pass",len(C),list(map(str,sep)),
            list(map(str,margins)))

for n in range(9,21):
    den,W=make_map(n)
    if n==9:
        assert tuple(Q(v,den) for v in W[2,3])==(Q(5,18),Q(355,84),Q(85,36))
        for t in (Q(-1),Q(-1,2)):
            print("n=9 maximal per-line G(t), including scale, line size, partition:",
                  str(t),max((at(g,t)/den,key) for key,g in line_cone(n,W)))
    print("n=",n,"map denominator=",den,test_cone(n,den,W),flush=True)
```
