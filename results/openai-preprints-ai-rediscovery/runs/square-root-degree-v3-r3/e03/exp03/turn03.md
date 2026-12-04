```python
from math import comb
from itertools import combinations_with_replacement, product
from collections import Counter
from functools import lru_cache

Q=(36,-64,44)
D=(1,3,5)
types=[(0,0,0,0),(1,0,-6,5),(1,1,-2,17),(2,0,-12,10),
       (3,0,-18,15),(4,1,-16,28),(5,1,-22,33)]
def K(n,k,r):
    if not 0<=r<=n: return 0
    return sum((-1)**j*comb(r,j)*comb(n-r,k-j)
               for j in range(max(0,k-n+r),min(k,r)+1))

@lru_cache(None)
def options(i,j):
    a,e,b,c=types[i]
    A,E,B,C=types[j]
    I,J=(a,b,c),(A,B,C)
    # Each row is the shell sum on the other 11 vertices, with
    # signs u,v fixed. It is affine in the two pair incidences p,q.
    rows=[]
    for k,u,v in product(range(6),(-1,1),(-1,1)):
        N=16*comb(11,k)
        base=sum((z-x-y)*K(11,k,d)+(u*x+v*y)*K(11,k,d-1)
                 for z,x,y,d in zip(Q,I,J,D))
        P,R=(K(11,k,d)-(u+v)*K(11,k,d-1)+u*v*K(11,k,d-2) for d in (3,5))
        rows.append((N,base,P,R))
    out=[]
    for p,h in product(range(-256,257),range(2)):
        q=8*(e+E-h)-p
        if all(abs(s)<=N and (N-s)%32==0 for N,base,P,R in rows
               for s in [base+P*p+R*q]):
            out.append((p,q))
    return tuple(out)

for i,j in combinations_with_replacement(range(len(types)),2):
    print("pair",i,j,options(i,j))

for t in combinations_with_replacement(range(len(types)),13):
    if sum(types[i][0] for i in t)!=36 or sum(types[i][1] for i in t)!=4: continue
    if sum(types[i][2] for i in t)!=-192 or sum(types[i][0]**2 for i in t)>148: continue
    bad=[]
    for i in set(t):
        rest=list(t)
        rest.remove(i)
        dp={(0,0)}
        for j in rest:
            dp={(s+p,r+q) for s,r in dp for p,q in options(*sorted((i,j)))}
        if (2*types[i][2],4*types[i][3]) not in dp: bad.append(i)
    print("profile",sorted(Counter(t).items()),"impossible vertex rows",bad)
```
