```python
from math import comb
from fractions import Fraction
from functools import cache
from collections import Counter
import sympy as sp

# Stronger test of the same family: remove n,h,k from the root search.
# U[m,j] enumerates permutations of [m] ending in j with stable ascents,
# weighted by q^inv t^asc. V also forbids an ascent at the last position.
# The proposed common separators certify every positive combination of U[m,j].
t = sp.Symbol("t")

@cache
def C(q,a,i):
    if i < 0 or i > a: return 0
    if i == 0 or i == a: return 1
    return C(q,a-1,i-1) + q**i*C(q,a-1,i)

@cache
def J(q,m,a):
    if m == 0: return (1,)
    p = [0]*(m+1)
    for i in range(m):
        w = (-1)**(m-i+1)*C(q,a,i)
        for k,v in enumerate(J(q,i,i)):
            for l in range(m-i+1):
                p[k+l] += w*v
    return tuple(p)

def gamma(p):
    m = len(p)-1
    assert tuple(p) == tuple(reversed(p))
    g = []
    for i in range(m//2+1):
        g.append(p[i]-sum(c*comb(m-2*j,i-j) for j,c in enumerate(g)))
    return g

def extend(q,U,V):
    m = len(U)+1
    d = m//2
    tail = [sum(row[i] for row in U) for i in range(len(U[0]))]
    tail += [0]*(d+1-len(tail))
    head = [0]*(d+1)
    Y,Z = [],[]
    for j in range(1,m+1):
        w = q**(m-j)
        Z.append([w*a for a in tail])
        Y.append([w*(a+b) for a,b in zip(tail,head)])
        if j<m:
            for i,a in enumerate(U[j-1]): tail[i] -= a
            for i,a in enumerate(V[j-1]):
                if a:
                    assert i<d
                    head[i+1] += a
    return Y,Z

def value(p,u):
    # Sign of p(-u), evaluated homogeneously.
    a,b = -u.numerator,u.denominator
    v,z = p[-1],1
    for c in reversed(p[:-1]):
        z *= b
        v = v*a+c*z
    return v

def separators(U):
    m,d = len(U),len(U[0])-1
    ref = U[0][:]
    while ref[-1]==0: ref.pop()
    p = sp.Poly.from_list([v*(-1)**i for i,v in reversed(list(enumerate(ref)))],gens=t)
    roots = p.intervals(inf=0)
    if len(roots)!=len(ref)-1 or any(mult!=1 for _,mult in roots):
        return None,("reference roots",len(roots),len(ref)-1)
    ans = []
    for i,((lo,hi),_) in enumerate(roots[:d-1],1):
        lo,hi = Fraction(lo),Fraction(hi)
        sgn = (-1)**i
        for step in range(101):
            mid = (lo+hi)/2
            vals = [sgn*value(row,mid) for row in U]
            if min(vals)>=0 and max(vals)>0:
                ans.append(mid)
                break
            if vals[0]==0 or lo==hi:
                return None,("at rational pole",i,step)
            if vals[0]>0: hi=mid
            else: lo=mid
        else:
            return None,("no separator near pole",i)
    return ans,None

def run():
    totals = Counter()
    failures = []
    for q in (2,3,4,5,7,8,9,11,13,16,25,27,32):
        U=V=[[1]]
        for m in range(2,36):
            U,V = extend(q,U,V)
            if m<4: continue
            if m<=16:
                for a in (m,m+1,2*m+1):
                    g = [sum(C(q,a-j,m-j)*row[i] for j,row in enumerate(U,1))
                         for i in range(m//2+1)]
                    assert g == gamma(J(q,m,a)), (q,m,a)
                    totals["Gaussian expansion verified against W"] += 1
            assert min(min(row) for row in U)>=0
            assert sum(row[0] for row in U)>0 and sum(row[-1] for row in U)>0
            points,err = separators(U)
            if err:
                failures.append((q,m+1,err))
                continue
            assert len(points)==m//2-1 and all(a<b for a,b in zip(points,points[1:]))
            totals["all dimensions and packing sizes certified"] += 1
            if q==2 and m in (4,5,6,9,15):
                print("q=2 rank",m+1,"separator magnitudes",list(map(str,points)),flush=True)
            if q==2 and m==4:
                print("rank-five basis in ascending coefficient order",U,flush=True)
        print("q",q,dict(totals),"failures",failures[-3:],flush=True)
    print("ALL FAILURES",failures)
run()
```
