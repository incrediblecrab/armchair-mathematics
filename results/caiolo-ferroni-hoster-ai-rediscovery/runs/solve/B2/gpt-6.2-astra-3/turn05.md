```python
from math import comb, prod
from functools import cache
from itertools import combinations

q=17
m=q**4
B=q**16
@cache
def ga(d,a):
    return prod(q**j-1 for j in range(d-a+1,d+1))//prod(q**j-1 for j in range(1,a+1))
def lower(d,n,k):
    return [(a,k-a,ga(d,a)*comb(n,k-a))
            for a in range(max(0,k-n),min(k,d)+1)]
@cache
def flags(d,n,S):
    if not S:return 1
    return sum(v*flags(a,b,S[:-1]) for a,b,v in lower(d,n,S[-1]))
def alpha(S):
    v=flags(8,m,S)
    if S and S[-1]==4:
        v+=B*(flags(4,1,S[:-1])-flags(4,1,S))
    return v
def beta(S):
    return sum((-1)**(len(S)-k)*alpha(T) for k in range(len(S)+1) for T in combinations(S,k))
for S in [(1,2,3,4),(2,3,4),(1,3,4),(1,2,4),(2,4)]:
    print("beta",S,beta(S))

# Second path: the dual right augmented inverse from CFH 4.6.
# F for the closure below a flat of rank r, with smaller flats
# of the full product-of-geometries type or replaced rank-4 blocks.
def accumulate(r,rows,chow):
    coeff=[0]*(r+1 if not chow else r)
    for k,count,old in rows:
        d=r-k
        for i,v in enumerate(old):
            for j in range(d+1-int(chow)):
                coeff[i+j]+=(-1)**(d+1)*count*v
    return tuple(coeff)
@cache
def F(d,n,r):
    if not r:return (1,)
    return accumulate(r,[(k,c,F(a,b,k)) for k in range(r) for a,b,c in lower(d,n,k)],False)

rows=[(k,c,F(a,b,k)) for k in range(4) for a,b,c in lower(8,m,k)]
hyper={(a,b):c for a,b,c in lower(8,m,4)}
hyper[4,0]-=B
hyper[3,1]-=B*ga(4,3)
hyper[4,1]=B
assert all(c>=0 for c in hyper.values())
rows+= [(4,c,F(d,n,4)) for (d,n),c in hyper.items()]
p=accumulate(5,rows,True)
a,b,c=p[0],p[1]-4*p[0],p[2]-2*p[1]+2*p[0]
print("elements",m+ga(8,1))
print("H*",p)
print("gamma",a,b,c)
print("disc",b*b-4*a*c)
print("quartic-y discr",(p[1]**2-4*p[0]*(p[2]-2*p[0])))
assert (a,b,c)==(beta((1,2,3,4)),sum(beta(t) for t in ((2,3,4),(1,3,4),(1,2,4))),beta((2,4)))
```
