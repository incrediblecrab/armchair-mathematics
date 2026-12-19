```python
from functools import cache
from math import comb
from time import monotonic
from collections import Counter
import numpy as np

# Follow the (52,12,1) row with five independently variable powers.
# Try to certify every midpoint, not just evaluate large powers.
L=((0,2),(2,4),(2,7),(4,6),(4,7))
R=((0,6),(1,6),(2,4),(2,6),(4,6))
def reflect(e): return tuple(sorted((-x)%14 for x in e))
seed=L+tuple(map(reflect,R))+((0,7),)
arcs=((1,13),(3,11),(5,9),(9,11),(7,9))
def fixed(a,b,c,u,v):
    return (-a,c-b,b-c,-c,0,b-c-v,-b,-b-u,u,-u)

@cache
def C(n,k):
    return comb(n,k) if 0<=k<=n else 0

# In the preceding face sum set (K,L0,J,P,H,T)=(c,b-a,c-a,b,b,0).
# Put i=a-h, D=c+v, and d=i+j. The z exponent is D-b-d.
# Two Vandermonde sums over r and s reduce the allocation weight to
# sum_l C(i,l) C(c+i-l,i) C(j,l) C(D-l,j).
def weight(c,v,i,j):
    if i>c or j>c+v: return 0
    return sum(C(i,l)*C(c+i-l,i)*C(j,l)*C(c+v-l,j)
               for l in range(min(i,j)+1))
def formula(a,b,c,u,v):
    out=[0]*(2*b+1)
    for i in range(min(a,b,c)+1):
        for j in range(min(b,c+v)+1):
            out[i+j]+=C(a,i)*C(b,i)*C(c,i)*C(b,j)*C(b+u,j)*weight(c,v,i,j)
    # The l=0 term is positive throughout this rectangle. Thus this
    # row has interval support even when all five powers are unbounded.
    assert sum(bool(x) for x in out)==1+min(a,b,c)+min(b,c+v)
    return {c+v-b-d:x for d,x in enumerate(out) if x}

rad=512
U=tuple(rad**i for i in range(11))
def mul(A,B):
    P=Counter()
    for x,a in A.items():
        for y,b in B.items(): P[x+y]+=a*b
    return P
@cache
def arc(a,b):
    if b-a in (1,13): return {0:1}
    if (a,b) in seed: return {U[seed.index((a,b))]:1}
    t,u,v=next((t,u,v) for t,(u,v) in enumerate(seed) if a<u<b<v or u<a<v<b)
    i,j,k,l=sorted((a,b,u,v))
    p=mul(arc(i,j),arc(k,l))+mul(arc(i,l),arc(j,k))
    return {x-U[t]:y for x,y in p.items()}
def direct(m):
    p={0:1}
    for e,n in sorted(zip(arcs,m),key=lambda en:len(arc(*en[0]))):
        for _ in range(n): p=mul(p,arc(*e))
    r=sum(x*y for x,y in zip(fixed(*m),U))
    return {(x-r)//U[-1]:v for x,v in p.items() if (x-r)%U[-1]==0}
for m in ((1,1,2,1,1),(1,2,1,0,1),(2,1,1,1,0),(0,2,2,1,0),(1,1,2,0,2)):
    assert direct(m)==formula(*m)
    print("Ptolemy confirmed",m,sorted(formula(*m).items()),flush=True)
assert tuple(formula(2,2,4,2,2).get(q,0) for q in range(5))==(23796,24000,6580,128,1)

def newton(arr):
    arr=arr.copy()
    for axis in range(arr.ndim):
        h=np.moveaxis(arr,axis,0)
        diff=h.copy()
        for order in range(1,len(h)):
            diff=diff[1:]-diff[:-1]
            h[order]=diff[0]
    return arr

# For fixed b the full row has at most 2b+1 positions. Each A_d is a
# polynomial in a,c,u,v of multidegree <= (b,3b,b,b). Although C(D-l,j)
# is written as zero for D<l, such points have C(c,i)=0 when l<=i.
# The same polynomial therefore works on the whole nonnegative orthant.
# Exact finite differences on the doubled degree box give the coefficients
# of A_d^2-A_{d-1}A_{d+1} in a product of four binomial bases.
def certify(b):
    shape=(2*b+1,6*b+1,2*b+1,2*b+1)
    na,nc,nu,nv=shape
    grid=[np.zeros(shape,dtype=object) for _ in range(2*b+1)]
    for i in range(b+1):
        A=np.array([C(a,i)*C(b,i) for a in range(na)],dtype=object)[:,None,None,None]
        for j in range(b+1):
            B=np.array([C(b,j)*C(b+u,j) for u in range(nu)],dtype=object)[None,None,:,None]
            S=np.array([[C(c,i)*weight(c,v,i,j) for v in range(nv)] for c in range(nc)],
                       dtype=object)[None,:,None,:]
            grid[i+j]+=(A*B)*S
    positive=zero=negative=0
    bad=None
    for d in range(1,2*b):
        delta=grid[d]*grid[d]-grid[d-1]*grid[d+1]
        if np.any(delta<0):
            a,c,u,v=map(int,np.argwhere(delta<0)[0])
            m=(a,b,c,u,v)
            print("CANDIDATE",seed,arcs,m,fixed(*m),"q",c+v-b-d,
                  "whole row",sorted(formula(*m).items()),flush=True)
            return False
        coeff=newton(delta)
        neg=int(np.count_nonzero(coeff<0))
        pos=int(np.count_nonzero(coeff>0))
        positive+=pos
        zero+=coeff.size-pos-neg
        negative+=neg
        if neg and bad is None:
            e=tuple(map(int,np.argwhere(coeff<0)[0]))
            bad=(d,e,coeff[e])
    print("middle crossing power",b,"midpoint polynomials",2*b-1,
          "Newton coefficients (+,0,-)",(positive,zero,negative),
          "all a,c,u,v certified" if negative==0 else ("inconclusive basis coefficient",bad),
          flush=True)
    return True

start=monotonic()
for b in range(1,8):
    if not certify(b): break
    if monotonic()-start>110: break
print("seconds",round(monotonic()-start,2))
```
