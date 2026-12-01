```python
from math import comb, gcd
from functools import cache, reduce
from itertools import accumulate
import sympy as sp

x = sp.Symbol("x")

def trim(a):
    a = list(a)
    while a and not a[-1]:
        a.pop()
    return tuple(a)

def add(*ps):
    return trim(sum(p[i] for p in ps if i < len(p))
                for i in range(max(map(len, ps), default=0)))

def scale(p, c):
    return tuple(c*v for v in p)

def primitive(p):
    p = trim(p)
    return tuple(v//reduce(gcd, p) for v in p) if p else ()

def states(rmax, q):
    # A forbids an initial descent; B requires one; all descents are isolated.
    A, B = [(1,)], [()]
    for m in range(1, rmax+1):
        T = [add(a,b) for a,b in zip(A,B)]
        yield m,A,B,T
        Ap,Bp = [],[]
        for k in range(m+1):
            w = q**(m-k)
            Ap.append(scale(add(*T[k:]), w))
            Bp.append(scale(trim((0,)+add(*A[:k])), w))
        A,B = Ap,Bp

@cache
def nonpositive(p):
    if len(p)<2:
        return True
    f = sp.Poly.from_list(p[::-1], x, domain=sp.ZZ).sqf_part()
    return f.count_roots(-sp.oo,0) == f.degree()

@cache
def precedes(f,g):
    # For separately real-rooted polynomials with positive leading coefficients,
    # f precedes g iff g/f has a nonnegative linear slope and negative
    # residues at its poles. The signed Euclidean algorithm tests this
    # without perturbing shared roots or computing approximate roots.
    if not f or not g:
        return True
    assert min(f)>=0 and min(g)>=0 and nonpositive(f) and nonpositive(g)
    while f:
        if not (len(f)<=len(g)<=len(f)+1 and f[-1]>0 and g[-1]>0):
            return False
        h = g
        while len(h)>=len(f):
            s = len(h)-len(f)
            h = primitive(add(scale(h,f[-1]), (0,)*s+scale(f,-h[-1])))
        if not h:
            return True
        if len(h)!=len(f)-1 or h[-1]>=0:
            return False
        f,g = scale(h,-1), f
    return True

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
            # Reduced, sign-twisted reverse characteristic kernel, low degree first.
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
        # Induction invariant to test: A_0,...,A_last,B_0,...,B_last form
        # one ordered interlacing list, and T_0,...,T_last form another.
        for seq in (A+B,T):
            seq=[primitive(p) for p in seq if p]
            for i,f in enumerate(seq):
                for g in seq[i+1:]:
                    assert precedes(f,g), ("order failure",q,r,f,g)
                    orders+=1
        for n in sorted(set([r,r+1,r+2,r+3,r+8,40])):
            actual=gamma(incidence(n,r,q))
            predicted=add(*(scale(a,G(n-1-k,r-1-k,q)) for k,a in enumerate(A)))
            assert actual==predicted, ("gamma failure",q,r,n,actual,predicted)
            matches+=1
            if (q,r,n)==(2,7,10):
                p=primitive(actual)
                def homog(a,b):
                    return sum(v*a**i*b**(len(p)-1-i) for i,v in enumerate(p))
                print("primitive gamma",p,"signed evaluations at 0,-3/13,-1,-inf",
                      (p[0],homog(-3,13),homog(-1,1),(-1)**(len(p)-1)*p[-1]),flush=True)
    print("q",q,"r=1..16: oriented interlacing pairs",orders,
          "exact incidence/weighted-permutation identities",matches,flush=True)
```
