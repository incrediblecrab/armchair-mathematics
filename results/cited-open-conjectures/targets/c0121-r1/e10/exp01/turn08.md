```python
from math import comb
from fractions import Fraction
from functools import cache
from collections import Counter
from time import monotonic
import sympy as sp

# Dilate the actual separated-mode example: all nine powers are n.
L=((1,7),(2,7),(3,7),(4,6),(4,7))
R=((0,6),(1,6),(2,4),(2,6),(4,6))
rL=(0,-1,2,-2,-1)
rR=(-2,0,-3,-1,1)
E=(1,3,5)
def C(n,k): return comb(n,k) if 0<=k<=n else 0

# Check the unsummed half rows directly by octagon Ptolemy; no support
# truncation, packed coefficients, or numerical arithmetic.
def direct_half(T,r,n):
    rad=128
    U=[rad**i for i in range(6)]
    def mul(P,Q):
        H=Counter()
        for x,a in P.items():
            for y,b in Q.items(): H[x+y]+=a*b
        return H
    @cache
    def arc(a,b):
        if b==a+1: return {0:1}
        if (a,b) in T+((0,7),): return {U[(T+((0,7),)).index((a,b))]:1}
        t,u,v=next((t,u,v) for t,(u,v) in enumerate(T) if a<u<b<v or u<a<v<b)
        i,j,k,l=sorted((a,b,u,v))
        P=mul(arc(i,j),arc(k,l))+mul(arc(i,l),arc(j,k))
        return {x-U[t]:c for x,c in P.items()}
    @cache
    def pw(e,h): return {0:1} if h==0 else mul(pw(e,h-1),arc(*e))
    opts=[[mul(pw((0,i),h),pw((i,7),n-h)) for h in range(n+1)] for i in E]
    H={0:1}
    for i in E: H=mul(H,pw((i,i+2),n))
    fixed=n*sum(x*y for x,y in zip(r,U))
    from itertools import product
    ans={}
    for k in product(range(n+1),repeat=3):
        P=H
        for g in range(3): P=mul(P,opts[g][k[g]])
        row={(x-fixed)//U[-1]:c for x,c in P.items() if not (x-fixed)%U[-1]}
        if row: ans[k]=row
    return ans

def individual(n,k):
    a,b,t=k
    assert a+b+t==2*n
    # In left labels let X=(1+E)/D. On the maximum-B face the
    # choices at vertex 5 are X and X/A+z(C+X)/(CE).
    # If h z's were selected, exponent extraction from the locals
    # (C+A)^n (C+X)^n X^n/(BE)^n gives these four binomials.
    P={h:C(t,h)*C(n,h)*C(n+h,h)*C(2*n,h) for h in range(t+1)}
    # On the minimum-C' face write X'=(1+A'/D')/B', Y'=A'/E'.
    # The variable part is (1+B'z)^a (X')^(n-b)(X'+z)^b
    # (X'+Y')^(n-t)(X'+Y'+z)^(n+t). After extracting the off-z
    # monomial let j count Y', r count those from the (X'+Y') slots.
    # Vandermonde over the number of X' choices gives C(2n+r,r).
    Q={}
    for j in range(n+1):
        v=C(3*n,n-j)*C(a,n-j)*sum(C(n-t,r)*C(n+t,j-r)*C(2*n+r,r)
                                      for r in range(min(n-t,j)+1))
        if v: Q[3*n-j]=v
    return P,Q

for n in (1,2):
    LH=direct_half(L,rL,n)
    RH=direct_half(R,rR,n)
    for k in list(LH):
        assert sum(k)==2*n
        P,Q=individual(n,k)
        assert P==LH.pop(k) and Q==RH.pop(tuple(n-x for x in k))
    assert not LH and not RH
    print("both complete Ptolemy half rows agree, all allocations, n =",n,flush=True)

def full(n):
    # For fixed third allocation t and right Y' count j, sum the
    # paired binomial weights of the first two allocations:
    # sum_a C(n,a) C(n,2n-t-a) C(a,n-j) = C(n,j) C(n+j,t).
    # The bridge denominator changes 3n-j+h to h-j.
    ct=[[C(i,k) for k in range(min(n,i)+1)] for i in range(3*n+1)]
    H=[ct[n][h]*ct[n+h][h]*ct[2*n][h] for h in range(n+1)]
    J=[ct[3*n][n-j]*ct[n][j] for j in range(n+1)]
    V=[ct[2*n+r][r] for r in range(n+1)]
    row=[0]*(2*n+1)
    for t in range(n+1):
        left=[H[h]*ct[t][h] for h in range(t+1)]
        rv=[ct[n-t][r]*V[r] for r in range(n-t+1)]
        for j in range(n+1):
            s=sum(rv[r]*ct[n+t][j-r] for r in range(min(n-t,j)+1))
            right=J[j]*ct[n+j][t]*ct[n][t]*s
            for h,p in enumerate(left): row[n+h-j]+=p*right
    return row

def extremes(n):
    modes=[]
    for k in ((0,n,n),(n,0,n),(n,n,0)):
        P,Q=individual(n,k)
        W=Counter()
        for h,x in P.items():
            for e,y in Q.items(): W[e+h-3*n]+=x*y
        modes.append(tuple(sorted(q for q,v in W.items() if v==max(W.values()))))
    return modes

start=monotonic()
x=sp.Symbol("x")
for n in (*range(1,33),40,48,64,80,96,128,160):
    r=full(n)
    # The allocation (n,0,n) alone gives all h,j in [0,n].
    assert len(r)==2*n+1 and min(r)>0
    if n==1: assert r==[8,22,12]
    if n==2: assert r==[216,6048,22122,7344,540]
    for i in range(1,2*n):
        if r[i]**2 < r[i-1]*r[i+1]:
            print("CANDIDATE n",n,"L,R in reflected labels",L,R,"off exponents",
                  tuple(n*a for a in rL+rR),"q",i-n,"exact triple",r[i-1:i+2],flush=True)
            raise SystemExit
    ratio,i=min((Fraction(r[i]**2,r[i-1]*r[i+1]),i) for i in range(1,2*n))
    ulc=all(r[i]**2*i*(2*n-i)>=r[i-1]*r[i+1]*(i+1)*(2*n-i+1)
            for i in range(1,2*n))
    if n<=7:
        # Count with multiplicity via square-free decomposition and
        # exact Sturm counts, not floating-point root approximations.
        p=sp.Poly.from_list(r[::-1],x)
        nr=sum(mult*g.count_roots(-sp.oo,0) for g,mult in p.sqf_list()[1])
        print("n",n,"negative real roots/degree",nr,p.degree(),"ULC",ulc,flush=True)
    if n in (1,2,3,8,16,32,48,64,80,96,128,160):
        print("n",n,"q at minimum",i-n,"ratio" if n<=3 else "floor(10^6 * ratio)",
              ratio if n<=3 else int(10**6*ratio),"extreme allocation mode sets",extremes(n),
              "ULC",ulc,"whole row" if n<=3 else "",r if n<=3 else "",flush=True)
    if monotonic()-start>160: break
print("seconds",round(monotonic()-start,2))
```
