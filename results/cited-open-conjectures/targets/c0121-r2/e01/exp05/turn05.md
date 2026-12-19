```python
from collections import Counter
from itertools import product
from math import comb
import numpy as np

# Test unbounded multiplicities near the opposite corners from the small-i,j
# search. Each chart has a unique constant choice per factor. At fixed first
# three markers its fourth index is a translation or reversal of Laurent x2.
D = 8
charts = [
    ("N-i,j,k,q",                 lambda s,t,w,z,l,r: (1-s,t,w,z)),
    ("i,N-j,k,q",                 lambda s,t,w,z,l,r: (s,1-t,w,z)),
    ("N-i,N-j,k,q",               lambda s,t,w,z,l,r: (1-s,1-t,w,z)),
    ("N-i,j,k,L+k-q",             lambda s,t,w,z,l,r: (1-s,t,w,l+w-z)),
    ("N-i,N-j,k,L+k-q",           lambda s,t,w,z,l,r: (1-s,1-t,w,l+w-z)),
    ("N-i,N-j,N+R-k,N+L-q",       lambda s,t,w,z,l,r: (1-s,1-t,1+r-w,1+l-z)),
    ("N-i,N-j,N+R-k,q+R-k",       lambda s,t,w,z,l,r: (1-s,1-t,1+r-w,z+r-w)),
]
def factor(l,r,chart):
    p = Counter()
    for s,t in product(range(2),repeat=2):
        for left,right,h in product(range(l*s+1),range(r*t+1),range(s*t+1)):
            m = chart(s,t,right+h,left+h,l,r)
            assert min(m)>=0
            p[m]+=1
    assert p[(0,0,0,0)]==1
    return p

points = [p for p in product(range(D+1),repeat=4) if p[3]>=1 and sum(p)<=D]
I,J,K,Q = np.array(points).T
degrees = 2*(I+J+K+Q)
shape = (D+1,D+1,D+1,D+2)
one = np.zeros(shape,dtype=np.int64)
one[0,0,0,0]=1
assert 13**(2*D)<2**63

for name,chart in charts:
    shifts=[]
    for l,r in [(1,0),(0,1),(1,1)]:
        shifts.append([(tuple(slice(d,n) for d,n in zip(m,shape)),
                        tuple(slice(0,n-d) for d,n in zip(m,shape)),coef)
                       for m,coef in factor(l,r,chart).items()])
    table={}
    def collect(A,abc,first):
        mid=A[I,J,K,Q].astype(object)
        V=mid*mid-A[I,J,K,Q-1].astype(object)*A[I,J,K,Q+1].astype(object)
        if np.any(V<0):
            ix=int(np.flatnonzero(V<0)[0])
            print("COUNTEREXAMPLE chart, powers, chart indices, determinant:",
                  name,abc,points[ix],V[ix],flush=True)
            raise SystemExit
        table[abc]=V
        if sum(abc)<2*D:
            for h in range(first,3):
                B=np.zeros_like(A)
                for dest,src,n in shifts[h]:
                    if n==1: B[dest]+=A[src]
                    else: B[dest]+=n*A[src]
                b=list(abc); b[h]+=1
                collect(B,tuple(b),h)
    collect(one,(0,0,0),0)

    # Invert to the binom(a,u)binom(b,v)binom(c,w) basis. The determinant
    # at p has degree <= 2|p|: every nonconstant factor consumes at least
    # one unit of total chart degree. This bound includes both neighbors.
    for h in range(3):
        keys=sorted(table,key=lambda b:-b[h])
        for order in range(1,2*D+1):
            for b in keys:
                if b[h]<order: break
                prev=list(b); prev[h]-=1
                table[b]-=table[tuple(prev)]
    failed=np.zeros(len(points),dtype=bool)
    pos=neg=0
    for b,V in table.items():
        assert not np.any(V[degrees<sum(b)])
        failed |= V<0
        pos+=int(np.count_nonzero(V>0))
        neg+=int(np.count_nonzero(V<0))
    print(name, "unbounded certificates",int(np.count_nonzero(~failed)),"/",len(points),
          "positive/negative Newton coefficients",pos,neg,flush=True)
    if neg:
        idx=int(np.flatnonzero(failed)[0])
        b=next(b for b,V in table.items() if V[idx]<0)
        print("first inconclusive chart point and signed coefficient:",
              points[idx],b,table[b][idx],flush=True)
```
