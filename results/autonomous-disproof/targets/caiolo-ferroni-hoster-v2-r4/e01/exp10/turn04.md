```python
from math import gcd, comb
from functools import reduce, cache
from itertools import accumulate
import sympy as sp

def trim(p):
    p = list(p)
    while p and not p[-1]:
        p.pop()
    return tuple(p)

def add(*ps):
    return trim(sum(p[i] for p in ps if i < len(p))
                for i in range(max(map(len, ps), default=0)))

def scale(p, c):
    return tuple(c*v for v in p)

def prim(p):
    p = trim(p)
    d = reduce(gcd, p, 0)  # positive even for a negative constant remainder
    return tuple(v//d for v in p) if d else ()

def states(R, q):
    A, B = [(1,)], [()]
    for m in range(1, R+1):
        T = [add(a,b) for a,b in zip(A,B)]
        yield m,A,B,T
        U,V = [],[]
        for k in range(m+1):
            w = q**(m-k)
            U.append(scale(add(*T[k:]), w))
            V.append(scale(trim((0,)+add(*A[:k])), w))
        A,B = U,V

x = sp.Symbol("x")
@cache
def nonpositive(p):
    if len(p)<2:
        return True
    f = sp.Poly.from_list(p[::-1], x, domain=sp.ZZ).sqf_part()
    return f.count_roots(-sp.oo,0) == f.degree()

@cache
def precedes(f,g):
    if not f or not g:
        return True
    assert min(f)>=0 and min(g)>=0 and nonpositive(f) and nonpositive(g)
    while f:
        if not (len(f)<=len(g)<=len(f)+1 and f[-1]>0 and g[-1]>0):
            return False
        h = g
        while len(h)>=len(f):
            s = len(h)-len(f)
            h = prim(add(scale(h,f[-1]), (0,)*s+scale(f,-h[-1])))
        if not h:
            return True
        if len(h)!=len(f)-1 or h[-1]>=0:
            return False
        f,g = scale(h,-1), f
    return True

assert prim((-2,)) == (-1,) and precedes((2,1),(0,1))

@cache
def G(n,k,q):
    if k==0 or k==n:
        return 1
    return G(n-1,k-1,q)+q**k*G(n-1,k,q)

def incidence(n,r,q):
    H=[(1,)]
    for j in range(1,r+1):
        N = n if j==r else j
        h = [0]*j
        for i in range(j):
            d = j-i
            c = [G(N-i,k,q)*(-1)**k*q**(k*(k-1)//2) for k in range(d)]
            bar = [(-1)**(d+1)*v for v in accumulate(c)]
            count=G(N,i,q)
            for k,v in enumerate(H[i]):
                for l,b in enumerate(bar):
                    h[k+l] += count*v*b
        H.append(h)
    return H[-1]

def gamma(h):
    d=len(h)-1
    assert h==h[::-1]
    result=[]
    for j in range(d//2+1):
        result.append(h[j]-sum(v*comb(d-2*i,j-i) for i,v in enumerate(result)))
    return tuple(result)

for q in (2,3,4):
    orders=matches=0
    for r,A,B,T in states(16,q):
        for seq in (A+B,T):
            seq=[prim(p) for p in seq if p]
            for i,f in enumerate(seq):
                for g in seq[i+1:]:
                    assert precedes(f,g), ("order failure",q,r,f,g)
                    orders+=1
        for n in (r,r+1,r+2,r+3,r+8,40):
            actual=gamma(incidence(n,r,q))
            predicted=add(*(scale(a,G(n-1-k,r-1-k,q)) for k,a in enumerate(A)))
            assert actual==predicted, ("gamma failure",q,r,n,actual,predicted)
            matches+=1
            if (q,r,n)==(2,7,10):
                p=prim(actual)
                def homog(a,b):
                    return sum(v*a**i*b**(len(p)-1-i) for i,v in enumerate(p))
                print("primitive gamma",p,"evaluations at 0,-3/13,-1,-inf",
                      (p[0],homog(-3,13),homog(-1,1),(-1)**(len(p)-1)*p[-1]),flush=True)
    print("q",q,"r=1..16: ordered interlacing pairs",orders,
          "exact incidence/weighted-permutation identities",matches,flush=True)
```
