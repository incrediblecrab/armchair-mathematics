```python
from math import comb
from fractions import Fraction
from itertools import product

for k in range(7):
    n = 6-k
    orbits = [(i,j) for i in range(k+1) for j in range(n+1)]
    N = {(i,j):comb(k,i)*comb(n,j) for i,j in orbits}
    W = {(i,j):3**(6-i-j) for i,j in orbits}
    A = {(i,j):4*(j-i)-(6-2*k) for i,j in orbits}
    ub,c = min((c*1024+sum(W[o]*N[o]*max(0,A[o]-c) for o in orbits), c)
               for c in set(A.values()))
    slack=(ub-3*1774)//4
    if slack<0:
        print(k,'already excluded',ub); continue
    # Orbit counts through weight 3 determine the symmetrized cubic everywhere.
    # At (u,v), the probability a given (i,j)-monomial is 1 on a random
    # orbit point equals binom(u,i)*binom(v,j)/N[i,j].
    low=sorted((o for o in orbits if sum(o)<=3),key=sum)
    high=[o for o in orbits if sum(o)>3]
    b={}
    lo={}
    def pred(u,v):
        return sum(x*comb(u,i)*comb(v,j) for (i,j),x in b.items() if i<=u and j<=v)
    def cost(o,x):
        return (N[o]-x if A[o]>c else x)*W[o]*abs(A[o]-c)//4
    nodes=0
    best=None
    example=None
    def search(t,spent):
        global nodes,best,example
        if t==len(low):
            nodes+=1
            X=dict(lo)
            for o in high:
                y=pred(*o)*N[o]
                if int(y)!=y or not 0<=y<=N[o]:return
                X[o]=int(y)
            if sum(W[o]*x for o,x in X.items())!=1024:return
            score=sum(A[o]*W[o]*x for o,x in X.items())//3
            if best is None or best<score: best,example=score,X
            return
        o=low[t]
        z=pred(*o)
        for x in range(N[o]+1):
            s=spent+cost(o,x)
            if s<=slack:
                lo[o]=x
                b[o]=Fraction(x,N[o])-z
                search(t+1,s)
                del b[o]
    search(0,0)
    print(k,'cutoff',c,'slack',slack,'completed low assignments',nodes,
          'best full score (low-orbit cost filter only)',best,'example',example)
    print('admissible low-orbit ranges',[(o, [x for x in range(N[o]+1) if cost(o,x)<=slack]) for o in low])
```
