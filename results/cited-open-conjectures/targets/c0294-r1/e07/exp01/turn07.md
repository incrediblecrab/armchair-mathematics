```python
from fractions import Fraction as F
from functools import cache
from math import comb
from sympy import symbols, Poly, expand

# Test the stronger conclusion for larger k without assuming that a
# previously certified Hamiltonian selection was also k-strong.
X,Y = symbols("X Y")
for c0,k0 in [(6,64),(16,2)]:
    c,k = c0+X,k0+Y
    A = c*(c-1)*k**2/4
    b = ((c-1)*k+1)/2
    # After k-1 deletions, a smaller nonsingleton end of size t has
    # S >= f(t) by its degree sum alone. On [4,b], f has no interior
    # minimum: its derivative has the sign of ((c-3)k+3-3t).
    def f(t):
        return t*((c-3)*k+3-t)**2/4
    for label,t in [("left",4),("right",b)]:
        P=Poly(expand(128*(f(t)-9*A/8)),X,Y)
        assert all(z>=0 for z in P.coeffs())
        print("rectangle",c0,k0,label,"constant",P.eval({X:0,Y:0}),
              "minimum nonzero coefficient",min(P.coeffs()))
    # If t is 1 or 3, some original semidegree is <= k. For z=1/2,
    # AM-GM on rooted Bernoulli factors bounds its union probability.
    p=2*c0*k0*(2*F(3,4)**(c0-1))**k0
    assert p<F(1,9)
    assert F(c0+1,c0)*F(3,4)**k0<1
    assert F(k0+1,k0)*2*F(3,4)**(c0-1)<1
    print("rectangle",c0,k0,"p < 1/9:",p<F(1,9))
    # Therefore all-failure would imply E[S] >= (1-p)*9A/8 > A.

def sq4(n,x,m):
    q,j=divmod(x,n)
    return (n-j)*(2*q-m)**2+j*(2*q+2-m)**2

@cache
def chernoff(m,h):
    if 2*h>=m:
        return F(1)
    if not h:
        return F(1,2**m)
    # Markov with z=h/(m-h); E[z^d] <= ((1+z)/2)^m.
    return F(m**m,2**m*h**h*(m-h)**(m-h))

@cache
def exact_tail(m,h):
    fair=F(sum(comb(m,j) for j in range(h+1)),2**m)
    assert 2*h<m
    for ones in range(h+1):
        for free in range(1,m-ones+1):
            a,b=m-2*ones,2*free
            if 0<a<b:
                v=sum(comb(free,j)*a**j*(b-a)**(free-j)
                      for j in range(min(free,h-ones)+1))
                assert v*fair.denominator<=b**free*fair.numerator
    return fair

def verify(c,k,exact):
    n,m,s=c*k,(c-1)*k,k-1
    A=F(n*m,4)
    rows=[]
    for t in (1,*range(3,(n-s)//2+1)):
        q,j=divmod(t,c)
        miss=(c-j)*comb(q,2)+j*comb(q+1,2)
        cap=comb(t,2)+s*t-miss
        total=n*m//2
        score=min(F(sq4(t,y,m)+sq4(n-t,total-y,m),4)
                  for y in {min(cap,t*m//2),min(cap,(t*m+1)//2)})
        rows.append((score,cap//t))
    scores=sorted({b for b,h in rows})
    lb=scores[0]
    for a,b in zip(scores,scores[1:]):
        if lb>A:
            break
        h=max(h for d,h in rows if d<b)
        if 2*h>=m:
            break
        p=2*n*(exact_tail(m,h) if exact else chernoff(m,h))
        if p>=1:
            break
        lb+=(b-a)*(1-p)
    return lb-A

cheap,hard,failed=[],[],[]
for c in range(6,16):
    for k in range(2,64):
        gap=verify(c,k,False)
        if gap>0:
            cheap.append((gap,c,k))
        else:
            gap=verify(c,k,True)
            (hard if gap>0 else failed).append((gap,c,k))
print("finite rectangle: total",len(cheap)+len(hard)+len(failed),
      "Chernoff passes",len(cheap),"smallest Chernoff margin at",min(cheap)[1:])
print("needed extremal Poisson-binomial replay (c,k,gap):",
      [(c,k,str(g)) for g,c,k in hard])
print("uncertified:",[(c,k,str(g)) for g,c,k in failed])
```
