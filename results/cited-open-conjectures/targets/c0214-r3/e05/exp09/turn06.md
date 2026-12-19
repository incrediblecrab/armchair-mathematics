```python
from fractions import Fraction
from itertools import product
from math import comb, factorial
from functools import lru_cache
import numpy as np

def blocks(c,a,w,b,v):
    m = a+b
    right = m+c
    mid, top = right-1, right+w-3
    rows = ([(top,top+v-1)]*b + [(mid,mid+w-1)]*a
            + [(i,right) for i in range(m+1,right+1)])
    return rows

@lru_cache(None)
def beta(i,j):
    return Fraction(factorial(i)*factorial(j),factorial(i+j+1))

def rect_derivative(c,a,w,b,v):
    # z=1-s. Integrate 2^(c-2) s^m z^A times
    #       s^(c-1)(3-2s) - (2s-1) R(s).
    m,A = a+b,c+w+v-5
    R = []
    if a >= 2:
        for i in range(a-1):
            R.append((comb(w-2+i,i),c+w-3,i+1))
        p = comb(w+a-4,a-2)
    else:
        p = int(w==2)
    R.append((p,c+w-3,a))
    for j in range(b-1):
        R.append((p*comb(v-2+j,j),A,a+1+j))
    val = 3*beta(m+c-1,A)-2*beta(m+c,A)
    for K,i,j in R:
        val -= K*(2*beta(m+i+1,A+j)-beta(m+i,A+j))
    exact = 2**(c-2)*val
    bound = 2**(c-2)*beta(m+c-1,A)
    assert exact >= bound > 0
    return exact,bound

def ideal_interpolation(rows):
    cells = [(i,j) for i,(l,r) in enumerate(rows) for j in range(l,r+1)]
    d = len(cells)
    bits = {p:1<<i for i,p in enumerate(cells)}
    assert d < 64
    I = np.array([0],np.uint64)
    moves = []
    for i,j in cells:
        x = np.uint64(bits[i,j])
        pred = np.uint64(bits.get((i-1,j),0)|bits.get((i,j-1),0))
        I = np.concatenate((I, I[(I&pred)==pred]|x))
        moves.append((x,pred))
    edges = []
    for x,pred in moves:
        u = np.flatnonzero(((I&x)==0)&((I&pred)==pred))
        edges.append((u,np.searchsorted(I,I[u]|x)))
    f = np.zeros(len(I),object)
    f[0] = 1
    vals = [0]
    for _ in range(d+1):
        for u,v in edges:
            f[v] += f[u]
        vals.append(f[-1])
    assert vals[1:3] == [1,len(I)]
    scaled = [0]*(d+1)
    D,fall = factorial(d),[1]
    for k in range(d+1):
        q = vals[0]*(D//factorial(k))
        for j,h in enumerate(fall):
            scaled[j] += q*h
        fall = [x-k*y for x,y in zip([0]+fall,fall+[0])]
        vals = [y-x for x,y in zip(vals,vals[1:])]
    assert vals == [0] and scaled[0]==0
    return Fraction(scaled[1],D),d,[j for j in range(1,d+1) if scaled[j]<=0]

controls = {(5,3,5,2,4):Fraction(147571,8562829275),
            (7,5,7,4,7):Fraction(10362706243,1537224456471228525),
            (7,3,7,4,7):Fraction(455964317108,13835020108241056725)}
for p,z in controls.items():
    exact,bound = rect_derivative(*p)
    assert exact==z
    print("control",p,"derivative",exact,"uniform lower bound",bound)

# Check the staircase cofactors and the simplified staircase kernel.
# With n=c-1, the c-1 free starts at t=0 give Pascal entries
# B[u,i]=binom(u,n-1-i) in descending u. The cofactor vector
# solves Bv=(1,-1,1,...), since det B=1.
import sympy as sp
s = sp.symbols("s")
for c in range(2,23):
    n = c-1
    V = [(-1)**i * 2**(n-1-i) for i in range(n)]
    assert all(sum(comb(u,n-1-i)*V[i] for i in range(n))==(-1)**(n-1-u)
               for u in range(n))
    # g[r]=[x^r](1+x)^n(1+sx)/(1+(1-s)x).
    g = [sp.Integer(1)]
    for r in range(1,n+2):
        g.append(sp.expand(comb(n,r)+s*comb(n,r-1)-(1-s)*g[-1]))
    H = int(c%2==1)-2**(c-2)*g[n+1]+sum(v*g[n-i] for i,v in enumerate(V))
    assert sp.expand(H-2**(c-2)*s**n*(3-2*s))==0
print("Pascal cofactor and staircase-kernel identities verified through c=22.")

# For a>=2, bound the top sum by extending the binomial series
# sum_j binom(v-2+j,j) z^j to s^(1-v). Combining its bound with
# the last middle term gives p*s^(c+w-4)*z^a. This is at most
# the missing tail of s^(c+w-3)*z*sum_i binom(w-2+i,i) z^i,
# since binom(w-2+i,i)>=p for i>=a-1. Thus 0<=R<=s^(c-2)*z.
# For a=1,w>2, R=0; for a=1,w=2, the same bound follows directly.
# At s>=1/2, the bracket is >=s^(c-2) by
# s*(3-2s)-(2s-1)*(1-s)=1; elsewhere it is >=s^(c-1).
nshapes = ncoeff = 0
bad = []
for p in product(range(2,5),range(1,4),range(2,5),range(1,3),range(2,5)):
    actual,d,nonpositive = ideal_interpolation(blocks(*p))
    predicted,_ = rect_derivative(*p)
    assert actual == predicted,(p,actual,predicted)
    nshapes += 1
    ncoeff += d
    if nonpositive:
        bad.append((p,nonpositive))
print("Independent full-shape ideal interpolations:",nshapes,
      "positive-degree coefficients:",ncoeff,"nonpositive:",bad)
```
