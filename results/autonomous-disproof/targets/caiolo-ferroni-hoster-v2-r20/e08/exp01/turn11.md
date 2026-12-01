```python
from fractions import Fraction
from itertools import product
from functools import cache
from math import comb

# Stress the proposed averaging proof when large sparse planes and dense
# planes occur in the same matroid. Truncate a direct sum of possibly
# different uniform/projective geometries to rank five. Keep each
# summand distinguishable; no assumption that the summands share a field.
@cache
def gaussian(q,d,i):
    if i<0 or i>d: return 0
    if i==0 or i==d: return 1
    return gaussian(q,d-1,i-1)+q**i*gaussian(q,d-1,i)

@cache
def factor(kind,r,n):
    if kind=="P":
        size=[(n**i-1)//(n-1) for i in range(r+1)]
        m=[n**comb(i,2) for i in range(r+1)]
        lower=lambda i,j: gaussian(n,j,i)
    else:
        size=[*range(r),n]
        m=[1]*r+[comb(n-1,r-1)]
        lower=lambda i,j: 1 if i==j else comb(size[j],i)
    # a[i], u[i] are the absolute Mobius number and the sum of
    # contracted absolute numbers at all points in a lower interval.
    if kind=="P":
        u=[0]+[size[i]*n**comb(i-1,2) for i in range(1,r+1)]
    else:
        u=[0]+list(range(1,r))+[n*comb(n-2,r-2)]
    return size,m,u,[[lower(i,j) for j in range(r+1)] for i in range(r+1)]

@cache
def layout(ranks):
    types=sorted((z for z in product(*(range(min(4,r)+1) for r in ranks))
                  if sum(z)<=4),key=sum)
    layers=[[i for i,z in enumerate(types) if sum(z)==k] for k in range(5)]
    comparable=[[(i,tuple(zip(z,w))) for i,z in enumerate(types)
                 if i<j and all(x<=y for x,y in zip(z,w))]
                for j,w in enumerate(types)]
    return types,layers,comparable

def test(config):
    from math import prod
    ranks=tuple(r for k,r,n in config)
    types,layers,comparable=layout(ranks)
    ff=[factor(*f) for f in config]
    n=sum(f[0][-1] for f in ff)
    size=[sum(f[0][j] for f,j in zip(ff,z)) for z in types]
    mult=[prod(f[3][j][r] for f,j,r in zip(ff,z,ranks)) for z in types]
    a=[prod(f[1][j] for f,j in zip(ff,z)) for z in types]
    u=[sum(av//f[1][j]*f[2][j] for f,j in zip(ff,z)) for av,z in zip(a,types)]
    # mu(x,1), summed over the entire type, by upper inversion. Compute
    # from all proper flats; the truncation top has rank 5 regardless.
    down=[[(i,prod(f[3][x][y] for f,(x,y) in zip(ff,ij))) for i,ij in v]
          for v in comparable]
    top=[-v for v in mult]
    for j in reversed(range(len(types))):
        for i,count in down[j]:
            top[i]-=count*top[j]
    A=abs(top[0])
    assert A==sum((-1)**sum(z)*m*v for z,m,v in zip(types,mult,a))
    U,V,T=(sum(abs(top[i])*a[i] for i in layers[k]) for k in (1,2,3))
    J=sum(abs(top[i])*u[i] for i in layers[3])
    # Compute the twice-averaged Weisner weights independently of top[].
    aw=uw=w0=Fraction()
    for j in layers[4]:
        h=size[j]
        w=(n-h)*mult[j]
        aa=uu=0
        for i,c in down[j]:
            if sum(types[i])!=3: continue
            c*=h-size[i]
            aa+=a[i]*c
            uu+=u[i]*c
        aw+=Fraction(w*aa,n*h)
        uw+=Fraction(w*uu,(n-1)*(h-1))
        w0+=Fraction(w*uu,n*h)
    assert (aw,uw)==(A,U)
    B,C=U+V+T-3*A,J-U-T+A
    return ((A,U,V,T,J),(Fraction(U*T,A*J),w0*T/(A*J)),B*B-4*A*C)

best=[None,None]
counts=[[0,0,0],[0,0,0]]
total=0
def run(c):
    global total
    if sum(f[1] for f in c)<5: return
    row,vs,delta=test(c)
    total+=1
    for j,v in enumerate(vs):
        counts[j][1+(v>1)-(v<1)]+=1
        if best[j] is None or v<best[j][0]:
            best[j]=v,c,row,delta

from itertools import combinations_with_replacement
for q in (2,7,31):
    # Include populations straddling several possible coatom-dominance
    # transitions. Repeated factors are independent summands.
    specs=sorted({("P",r,b) for r in (3,4,5) for b in (q,q*q)}|
                 {("U",r,n) for r in (2,3,4,5) for n in (r+1,q*q+3,q**4+1,q**7+1)})
    for c in combinations_with_replacement(specs,2): run(c)
    for c in combinations_with_replacement(
        [("P",3,q),("P",5,q*q),("P",4,q),("U",2,q**3+1),
         ("U",3,q**5+1),("U",4,q*q+3),("U",5,q**7+1)],3): run(c)
print("Configurations:",total)
for name,cnt,(v,config,row,delta) in zip(("actual quotient","uninflated quotient"),counts,best):
    print(name,"(<,=,>):",cnt,"minimum:",v)
    print("summands (P=PG(r-1,n), U=U(r,n)):",config)
    print("flags (A,W1,W2,W3,W13), gamma discriminant:",row,delta)
```
