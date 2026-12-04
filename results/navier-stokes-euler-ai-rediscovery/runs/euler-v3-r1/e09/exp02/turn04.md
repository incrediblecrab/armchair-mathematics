```python
from fractions import Fraction as Q
from functools import lru_cache
from math import comb, factorial

# Frequencies q are in the carrier basis; phys(q) is the Euclidean wave vector.
A = ((0,1,1),(-1,0,0),(1,0,0))
zero = (Q(0),)*3
def phys(q): return (q[0],2*q[1],3*q[2])
def l1(q): return sum(map(abs,q))
def dot(v,w): return sum(a*b for a,b in zip(v,w))
@lru_cache(None)
def modes(n):
    s=n+1
    return tuple((i,j,h) for i in range(-s,s+1)
                 for j in range(-s+abs(i),s-abs(i)+1)
                 for h in range(-s+abs(i)+abs(j),s-abs(i)-abs(j)+1,2))
@lru_cache(None)
def jet(n,q):
    if not any(q) or l1(q)>n+1 or (n+1-l1(q))%2: return zero
    if n==0:
        i=next(i for i in range(3) if q[i])
        return tuple(Q(q[i]*w,2) for w in A[i])
    k=phys(q)
    v=[Q(0)]*3
    for j in range(n):
        for l in modes(j):
            m=tuple(a-b for a,b in zip(q,l))
            if l1(m)>n-j: continue
            b=jet(j,l)
            z=-comb(n-1,j)*dot(k,b)
            if z:
                c=jet(n-1-j,m)
                for i in range(3): v[i]+=z*c[i]
    p=dot(k,v)/dot(k,k)
    return tuple(w-x*p for x,w in zip(k,v))
for n in range(4):
    print("order",n,"nonzero modes",sum(any(jet(n,q)) for q in modes(n)),
          "full d2 u3",sum(2*q[1]*jet(n,q)[2] for q in modes(n)),
          "doubled d2 u3",8*jet(n,(0,2,0))[2])

# Independent passive-scalar / linearized-vorticity formula at the extreme mode.
# S_N is the alternating binomial transform for k=2, L=1.
b=[Q(1)]
for m in range(8):
    b.append(b[-1]*Q(4*m*m-3,4*(m+1)**2+1))
for N in (2,4,6,8):
    S=sum((-1)**m*comb(N,m)*b[m] for m in range(N+1))
    coef=Q((2*N)**2,2**N*factorial(N+1))*S
    q=(0,N,0)
    assert all(not any(jet(n,q)) for n in range(N+1))
    direct=Q(4*N,factorial(N+1))*jet(N+1,q)[2]
    assert direct==coef
    print("frequency",phys(q),"first order",N+1,"S_N",S,"filtered gradient coefficient",coef)
```
