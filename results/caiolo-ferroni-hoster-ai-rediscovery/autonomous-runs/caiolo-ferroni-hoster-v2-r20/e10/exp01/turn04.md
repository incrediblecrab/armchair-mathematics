```python
from math import comb, gcd
from functools import cache, reduce
from itertools import accumulate
from fractions import Fraction
import numpy as np
from scipy.optimize import linprog
import sympy as sp

@cache
def C(n,k):
    return comb(n,k) if 0 <= k <= n else 0

def row(r, terms, chow):
    diff = [0]*(r+2)
    for k,m,p in terms:
        d = r-k
        m *= 1 if d%2 else -1
        for i,v in enumerate(p):
            u = m*v
            diff[i] += u
            diff[i+d+1-int(chow)] -= u
    h = tuple(accumulate(diff))[:r+1-int(chow)]
    assert h == h[::-1]
    return h

@cache
def boolean(k):
    return row(k, ((i,C(k,i),boolean(i)) for i in range(k)), False) if k else (1,)

def terms(a,t,r):
    for k in range(r):
        j = k-t+1
        m = C(a+t,k)-t*C(a,j)-C(a,j-1)
        if m:
            yield k,m,boolean(k)
        if C(a,j):
            yield k,C(a,j),product(j,t)

@cache
def product(a,t):
    return boolean(a+t-1) if t <= 2 else row(a+t-1,terms(a,t,a+t-1),False)

def gamma(n,s):
    D = n-4
    h = list(row(D+1,terms(s,n-s,D+1),True))
    g = []
    for i in range(D//2+1):
        v = h[i]
        g.append(v)
        for j in range(D-2*i+1):
            h[i+j] -= v*C(D-2*i,j)
    assert not any(h)
    return tuple(g)

# A and B refine stable-descent enumerators by first entry.
# B forbids a descent at the first position, so its rows are precisely
# the known common-interlacing family in the paper's Corollary 6.11.
@cache
def refined(r):
    if r == 1:
        return ((1,),),((1,),)
    A,B = refined(r-1)
    dim = 1+r//2
    newA,newB = [],[]
    for k in range(r):
        up = [sum(q[j] for q in A[k:]) if j<len(A[0]) else 0 for j in range(dim)]
        down = [0]+[sum(q[j] for q in B[:k]) if j<len(B[0]) else 0 for j in range(dim-1)]
        newA.append(tuple(a+b for a,b in zip(up,down)))
        newB.append(tuple(up))
    return tuple(newA),tuple(newB)

def cone_cert(v,columns):
    # Floating LP only suggests a support or a separating functional.
    # Every YES is validated by an exact nonnegative representation;
    # every NO by an exact Farkas certificate.
    scales = [max(abs(q[j]) for q in columns) or 1 for j in range(len(v))]
    mat = np.array([[q[j]/scales[j] for q in columns] for j in range(len(v))])
    rhs = np.array([v[j]/(v[0]*scales[j]) for j in range(len(v))])
    res = linprog(np.zeros(len(columns)), A_eq=mat, b_eq=rhs, bounds=(0,None),method="highs")
    if res.success:
        support = [i for i,a in enumerate(res.x) if a>1e-10]
        M = sp.Matrix([columns[i] for i in support]).T
        solutions = sp.linsolve((M,sp.Matrix(v)))
        for w in solutions:
            if all(a.is_Rational and a>=0 for a in w) and M*sp.Matrix(w)==sp.Matrix(v):
                return "YES",tuple(support)
    res = linprog(np.zeros(len(v)), A_ub=np.vstack((-mat.T,rhs)),
                  b_ub=[0]*len(columns)+[-1], bounds=(None,None),method="highs")
    if res.success:
        for B in (100,10**4,10**7):
            y = [Fraction(float(t)).limit_denominator(B)/s for t,s in zip(res.x,scales)]
            # Make the witness strictly positive on each column that meets
            # a tiny rounding error. All columns have positive coefficient sum.
            err = max([Fraction(0)]+[-sum(a*b for a,b in zip(q,y))/sum(q) for q in columns])
            y = [a+err for a in y]
            if sum(a*b for a,b in zip(v,y))<0:
                assert all(sum(a*b for a,b in zip(q,y))>=0 for q in columns)
                L = sp.ilcm(*[a.denominator for a in y])
                ints = [int(L*a) for a in y]
                g = reduce(gcd,ints)
                return "NO",tuple(t//g for t in ints)
    return "UNKNOWN",()

z = sp.Symbol("z")
first = None
for n in range(6,20):
    P = gamma(n,2)
    for s in range(2,n):
        g = gamma(n,s)
        q = tuple(C(s,2)*a+C(n,2)*(b-a) for a,b in zip(P,g))
        if s<=n-2:
            assert g[0] == C(n-1,3)-C(s,3)
        f = sp.Poly.from_list(q[::-1],gens=z)
        if first is None and f.count_roots(-sp.oo,sp.oo)<f.degree() and f.gcd(f.diff()).degree()==0:
            jumps = []
            for right in (False,True):
                signs = [sp.sign(h.LC())*(-1 if not right and h.degree()%2 else 1)
                         for h in f.sturm()]
                jumps.append(sum(a!=b for a,b in zip(signs,signs[1:])))
            first = (n,s,q,jumps)
print("first nonreal raw scaled Q: n,s,coefficients,Sturm variations at -inf,+inf:",first,flush=True)

for n in range(6,35):
    r = n-3
    g = {s:gamma(n,s) for s in range(2,n)}
    P = g[2]
    columns = [q[:len(P)] for q in refined(r)[1] if any(q)]
    bad = None
    supports = set()
    for l in range(2,n):
        for s in range(2,min(l,n-l+1)+1):
            w = tuple(C(s,2)*a+(C(n,2)-C(l,2))*(b-c)
                      for a,b,c in zip(g[l],g[s],P))
            status,cert = cone_cert(w,columns)
            if status != "YES":
                bad = (l,s,status,cert,w)
                break
            supports.add(cert)
        if bad:
            break
    print("n",n,"HS positive combinations on entire conditioned hull",
          bad or ("YES","number of LP supports",len(supports)),flush=True)
    if bad:
        break
```
