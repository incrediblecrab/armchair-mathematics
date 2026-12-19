```python
from itertools import combinations
from math import gcd, lcm
import sympy as sp

a,b,u,v,t = X = sp.symbols("a b u v t")

def nef_facets(q):
    h,k = q+1,q*q+1
    A = a+t
    forms = set()

    def add(expr):
        expr = sp.expand(expr)
        cs = [sp.Rational(expr.coeff(x)) for x in X]
        den = lcm(*(int(c.q) for c in cs))
        row = tuple(int(c*den) for c in cs)
        g = gcd(*row)
        if g:
            forms.add(tuple(z//g for z in row))

    # Orbit weights z in one interval [I,J] must satisfy Bz >= rhs
    # and cost.z = height(J)-height(I). All costs are positive and
    # B is nonnegative, so it suffices to bound the minimum cost.
    # Enumerate dual basic feasible solutions over Q, not floating point.
    def cover(total,cost,rows):
        n = len(cost)
        for inds in combinations(range(len(rows)),n):
            B = sp.Matrix([rows[i][0] for i in inds]).T
            if B.det() == 0:
                continue
            lam = B.inv()*sp.Matrix(cost)
            if min(lam) >= 0:
                add(total-sum(lam[j]*rows[i][1] for j,i in enumerate(inds)))

    # c and B are the exceptional spread-line and plane heights within H.
    for c,B in [(u,b),(u+t,b+t)]:
        add(c)
        add(B-c-q*v)                   # [point,H], point on spread line
        add(B-h*v)                     # [point,H], point off spread line
        cover(B,(h,q*q), [((1,0),0),((0,1),0),
                            ((h,0),c),((1,q),v)])  # [empty,H]
    add(v)
    # [line,E]: marked, other spread, nonspread meeting marked, skew nonspread
    for c,m in [(u+t,h),(u,0),(v,1),(v,0)]:
        add(A-h*b-m*t+q*c)

    # [point,E], in the quotient plane. On the marked line the quotient
    # has a distinguished point. Off it there is a nonincident point-line pair.
    cover(A,(1,q*h), [((1,0),u+t),((0,1),v),
                        ((1,q),b+t),((0,h),b)])
    cover(A,(1,h,q*q-1), [((1,0,0),u),((0,1,0),v),((0,0,1),v),
                            ((0,h,0),b+t),((1,1,q-1),b),((0,1,q),b)])

    # [empty,E]: two point orbits, on and off the marked spread line.
    cover(A,(h,h*q*q), [((1,0),0),((0,1),0),((h,0),u+t),
                          ((0,h),u),((1,q),v),((0,h),v),
                          ((h,q*q),b+t),((1,q*h),b)])
    assert all(row[-1] >= 0 for row in forms)
    return sorted(forms)

def nef_start(forms,a,b,u,v):
    lo = None
    for i,j,k,l,m in forms:
        z = i*a+j*b+k*u+l*v
        if not m:
            if z < 0:
                return None
        else:
            bound = -(z//m)
            lo = bound if lo is None else max(lo,bound)
    assert lo is not None
    return lo

def C2(n): return n*(n-1)//2
def C3(n): return n*(n-1)*(n-2)//6

# Blow up P^3 first at the plane-flats' points and then at the line-flats'
# disjoint strict transforms. n = degree of a line center's normal bundle.
def VP(q,a,b,u,v,t):
    h,k = q+1,q*q+1
    A,n,s = a+t,-2*q,a-h*b
    V = A**3-h*(b+t)**3-(h*k-h)*b**3
    P = C3(A-1)-h*C3(b+t)-(h*k-h)*C3(b)
    for count,c,sc in [(1,u+t,s-q*t),(k-1,u,s+t),
                       (q*h*h,v,s),(q*h*(k-h),v,s+t)]:
        V += count*(-3*c*c*sc+n*c**3)
        P += count*(-C2(c)*(sc-1)+n*C3(c+1))
    return V,P

def slopes(q,a,b,u,v):
    h = q+1
    N = q*q*(q*q-1)  # skew nonspread lines
    return (3*((a-u)**2-h*(b-u)**2-q*q*u*u-N*v*v),
            C2(a-u-1)-h*C2(b-u)-q*q*C2(u)-N*C2(v))

def analyze(q,forms,a,b,u,v):
    T = nef_start(forms,a,b,u,v)
    if T is None:
        return None
    V,P = VP(q,a,b,u,v,0)
    dV,dP = slopes(q,a,b,u,v)
    assert V+T*dV >= 0 and dV >= 0
    if V+T*dV == 0:
        if not dV:
            return T,None,None,dP,None
        B = T+1
    else:
        B = T
    p = P+B*dP
    # First integer t with both V(t)>0 and P(t)<0, if any.
    bad = B if p < 0 else (B+p//(-dP)+1 if dP < 0 else None)
    return T,B,p,dP,bad

assert VP(2,10,4,2,1,0) == (60,19)
for q in [2,3,4,5,7,8,9,11]:
    forms = nef_facets(q)
    h,k = q+1,q*q+1
    for aa,bb,uu,vv in [(1,0,0,0),(10,4,2,1),(14,7,1,2)]:
        V,P = VP(q,aa,bb,uu,vv,0)
        dV,dP = slopes(q,aa,bb,uu,vv)
        assert all(VP(q,aa,bb,uu,vv,i)==(V+i*dV,P+i*dP)
                   for i in [-2,1,3])
    if q==2:
        for par in [(10,4,2,1),(1,0,0,0)]:
            print("calibration (a,b,u,v), (V0,P0), slopes, [nef start,big start,P there,P slope,bad t]:",
                  par,VP(q,*par,0),slopes(q,*par),analyze(q,forms,*par))
    tested = feasible = big = negative_start = zero_min = bad_count = 0
    best = candidate = None
    for uu in range(8):
        for vv in range(8):
            b0 = max(uu+q*vv,h*vv)
            for bb in range(b0,b0+9):
                # Both lower bounds are necessary for SOME t: [line,E],
                # and the disjoint spread partition plus the off-line orbit.
                a0 = max(h*bb-q*min(uu,vv),uu+(k-1)*max(uu,vv))
                for aa in range(a0,a0+13):
                    par = aa,bb,uu,vv
                    info = analyze(q,forms,*par)
                    tested += 1
                    symmetric = aa >= max(k*max(uu,vv),h*bb-q*min(uu,vv))
                    assert symmetric == (info is not None and info[0]<=0)
                    if info is None: continue
                    feasible += 1
                    T,B,p,dP,bad = info
                    if B is None: continue
                    big += 1
                    negative_start += B < 0
                    zero_min += p == 0 and dP >= 0
                    if uu != vv and B<0:
                        key = (p,par,B,VP(q,*par,B),dP)
                        best = key if best is None else min(best,key)
                    if bad is not None:
                        bad_count += 1
                        if candidate is None:
                            candidate = (q,par,bad,VP(q,*par,bad))
    print("q,tested,nef rays,big rays,big at negative t,min=0,bad rays:",
          q,tested,feasible,big,negative_start,zero_min,bad_count)
    print("  closest asymmetric negative-offset endpoint (P,params,t,(V,P),P slope):",best)
    if candidate is not None: print("CANDIDATE:",candidate)
```
