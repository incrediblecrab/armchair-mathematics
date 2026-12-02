```python
from math import comb, factorial
from fractions import Fraction
from itertools import groupby
from functools import cache
import numpy as np

# Nested laminar realizations of the conflicting flags. At each marked
# position p, adjoin fresh coloops and truncate the resulting prefix to
# rank p. The prefix now has p+e elements, where e is cumulative excess.
# With b further free elements, truncate to rank r. This is T_r(N*):
# N has total capacity 5 and suffix capacities 5-e, by basis complementation.
# Variable b >= r+5-p-e ensures n >= r+5. The suffix capacities are positive.
witnesses = [
 ((4,5,5,6),(1,1,1,4)), ((3,6,7,7),(1,1,3,6)),
 ((3,4,7,8),(1,4,7,7)), ((4,4,8,9),(1,1,4,7)),
 ((4,5,5,9),(1,1,4,8)), ((4,5,9,10),(1,1,1,4)),
 ((3,7,11,12),(1,1,4,7)), ((4,4,8,12),(1,1,4,11)),
 ((5,8,11,14),(1,3,8,13)), ((4,5,9,14),(1,1,9,13)),
 ((7,11,15,16),(1,1,4,7)), ((4,8,12,16),(1,1,4,15)),
 ((4,8,13,17),(1,1,4,8)), ((4,9,13,18),(1,1,13,17)),
 ((4,9,14,19),(1,1,9,13)), ((4,8,12,20),(1,1,8,19)),
 ((5,10,15,21),(1,1,15,19)), ((4,9,13,22),(1,1,17,21))
]

BITS=320
BASE=1<<BITS

@cache
def C(n,k):
    return comb(n,k) if 0<=k<=n else 0

def top_row(S,p,R):
    # S[i][j] = sum over rank-i flats F of F*([0,F] x Boolean_j),
    # evaluated at x=BASE. Compute the new top row after truncation
    # by the right inverse recurrence for D, Prop. 4.6.
    top=[]
    for k in range(R-p+1):
        v=0
        for j in range(k+1):
            u=0
            for i in range(p):
                g=p+k-i-j
                a=S[i][j]
                y=(a << (BITS*(g+1)))-a
                u += y if g%2 else -y
            if j<k:
                g=k-j
                a=top[j]
                y=(a << (BITS*(g+1)))-a
                u += y if g%2 else -y
            v+=C(k,j)*u
        if p+k==0:
            top.append(1)
        else:
            a,rem=divmod(v,BASE-1)
            assert rem==0
            top.append(a)
    return top

def extend(S,p,a,R):
    # Add Boolean_a, retain its proper flats below rank p, install new top.
    rows=[]
    for i in range(p):
        lo=max(0,i-len(S)+1)
        hi=min(a,i)
        rows.append([sum(C(a,l)*S[i-l][j+l] for l in range(lo,hi+1))
                     for j in range(R-i+1)])
    return rows+[top_row(rows,p,R)]

def gamma(a,r):
    c=[]
    for i in range(r):
        v=a%BASE
        if v>BASE//2: v-=BASE
        c.append(v)
        a=(a-v)//BASE
    assert a==0 and c==c[::-1]
    g=[]
    for i in range((r-1)//2+1):
        g.append(c[i]-sum(x*C(r-1-2*j,i-j) for j,x in enumerate(g)))
    return tuple(g)

def tail(S,r,bmin):
    # Coefficients B_k in sum binom(b-bmin,k) B_k. Each B_k is computed
    # using only polynomial addition, the D recurrence and Vandermonde.
    A=[]
    for j in range(r):
        v=0
        for i in range(min(r-j,len(S))):
            a=S[i][j]
            g=r-i-j
            y=(a << (BITS*g))-a
            v+=y if g%2 else -y
        a,rem=divmod(v,BASE-1)
        assert rem==0
        A.append(a)
    return [gamma(sum(C(bmin,j-k)*A[j] for j in range(k,r)),r) for k in range(r)]

def dyad(a,b):
    low,high=a**.65*b**.35,a**.35*b**.65
    d=1
    while int(low*d)+1>=high*d: d*=2
    return Fraction(int(low*d)+1,d)

def separators(polys):
    cc=np.array(polys,float)
    cc/=cc.max(axis=1)[:,None]
    def roots(c):
        y=np.roots(c[::-1])
        if max(abs(y.imag))>1.e-9 or max(y.real)>=0: return None
        return np.sort(-y.real)
    rr=roots(cc[0])
    if rr is None: return
    lo,hi=rr[:-1].copy(),rr[1:].copy()
    h=len(rr)
    for _ in range(120):
        if any(lo>=hi): return
        pp=[dyad(a,b) for a,b in zip(lo,hi)]
        ok=True
        for j,p in enumerate(pp,1):
            v=np.array([(-float(p))**i for i in range(h+1)])
            y=(-1)**j*np.einsum('ij,j->i',cc,v)
            if min(y)<=0:
                ok=False
                ix=np.argmin(y/np.einsum('ij,j->i',cc,abs(v)))
                rr=roots(cc[ix])
                if rr is None: return
                lo=np.maximum(lo,rr[:-1]); hi=np.minimum(hi,rr[1:])
        if ok:
            assert all(c[0]>0 and c[-1]>0 for c in polys)
            for j,p in enumerate(pp,1):
                ev=[(-p.numerator)**i*p.denominator**(h-i) for i in range(h+1)]
                assert all((-1)**j*sum(a*b for a,b in zip(c,ev))>0 for c in polys)
            return tuple(map(str,pp))
    raise ArithmeticError("proposal loop")

for r in range(5,25):
    R=r-1
    base=[top_row([],0,R)]
    # For even the largest finite difference, n<=2r+4, and the number
    # of flags is <= n!. Thm 4.9 bounds each H* coefficient by 2^r n!.
    assert (1<<(2*r))*factorial(2*r+4)<BASE//2
    exhaustive=r<=13
    allowed=set()
    if not exhaustive:
        for P in witnesses[r-7]:
            # Include every prefix-cap relaxation of either witness.
            for bits in range(1<<len(P)):
                seq=tuple(P[i] for i in range(len(P)) if bits>>i&1)
                allowed.add(seq)
    polys=[]
    ncore=0
    def visit(P,S,p,e):
        global ncore
        ncore+=1
        polys.extend(tail(S,r,r+5-p-e))
        for q in range(p+1,r):
            for a in range(1,5-e):
                Q=P+(q,)*a
                if exhaustive or Q in allowed:
                    visit(Q,extend(S,q,q-p+a,R),q,e+a)
    visit((),base,0,0)
    assert ncore==(C(r+3,4) if exhaustive else len(allowed))
    pts=separators(polys)
    if pts is None:
        bad=[j//r for j in range(0,len(polys),r) if separators(polys[j:j+r]) is None]
        print(r,"nested cores",ncore,"unresolved individual tail bases",bad[:10],flush=True)
    else:
        print(r,"all prefixes" if exhaustive else "conflict-targeted",
              "nested cores",ncore,"tail polynomials",len(polys),
              "exact common separators",",".join(pts),flush=True)
```
