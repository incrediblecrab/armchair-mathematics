```python
from itertools import permutations
from collections import Counter
from fractions import Fraction as F
from functools import cache
from math import comb

# At t=q*z, q^(-binom(n,2))*G_n is the enumerator of permutations
# with stable descents, last position not a descent, weighted by
# q^(-(inv-des))*z^des. Check this independently against kernel inversion.
@cache
def gb(n,k,q):
    return 1 if k in (0,n) else gb(n-1,k-1,q)+q**k*gb(n-1,k,q)

@cache
def H(n,q):
    if n==0: return (1,)
    h=[0]*n
    red=[1]
    for k in range(1,n+1):
        for i,v in enumerate(red):
            for j,w in enumerate(H(n-k,q)):
                h[i+j]+=gb(n,k,q)*v*w
        red=[(q**k*red[i-1] if i else 0)-(red[i] if i<len(red) else 0)
             for i in range(len(red)+1)]
    return tuple(h)

def G(n,q):
    g=[]
    for i in range((n-1)//2+1):
        g.append(H(n,q)[i]-sum(v*comb(n-1-2*j,i-j) for j,v in enumerate(g)))
    return g

def plus(a,b): return a+b
def times(A,B):
    C=Counter()
    for (m,k,l),v in A.items():
        for (h,j,p),w in B.items(): C[m+h,k+j,l+p]+=v*w
    return C

# Counter coordinates (excess inversions, descents, length); check
# unique direct-sum decomposition and the exceptional terminal block.
raw={}; internal={}; terminal={}; perms={}; allblocks={0:Counter({(0,0,0):1})}
small_cost=Counter()
for n in range(1,10):
    raw[n]=Counter(); internal[n]=Counter(); terminal[n]=Counter()
    for p in permutations(range(n)):
        desc=[i+1 for i in range(n-1) if p[i]>p[i+1]]
        if any(b==a+1 for a,b in zip(desc,desc[1:])): continue
        k=len(desc)
        m=sum(p[i]>p[j] for i in range(n) for j in range(i+1,n))-k
        key=(m,k,n)
        last=(n-1 not in desc)
        if last: raw[n][key]+=1
        if any(max(p[:j])==j-1 for j in range(1,n)): continue
        internal[n][key]+=1
        if last: terminal[n][key]+=1
        if n>=3:
            assert n<=2*m+2 and n-2*k<=m and m+k>=n-1
            if m<=3: small_cost[m]+=2**(n-2*k)
    allblocks[n]=sum((times(allblocks[n-j],internal[j]) for j in range(1,n+1)),Counter())
    perms[n]=sum((times(allblocks[n-j],terminal[j]) for j in range(1,n+1)),Counter())
    assert perms[n]==raw[n]
    for q in (2,3,7):
        den=q**comb(n,2)
        assert [x*q**i for i,x in enumerate(G(n,q))]==[
            sum(b*den//q**m for (m,k,l),b in raw[n].items() if k==i)
            for i in range((n-1)//2+1)]
print("stable-descent inversion and block transform: ranks 1..9, q=2,3,7")
print("exact internal absolute-weight majorants for excess 1..3:",sorted(small_cost.items()))

# Uniform in rank: separators are z=-1/alpha^2, alpha=2*cos(theta),
# theta=j*pi/(r-1), j=1,...,floor((r-1)/2)-1. Monomer/dimer runs have
# scaled weights P_h=sin((h+1)*theta)/sin(theta). Thus P_(r-2)=0 and
# P_(r-1)=(-1)^j. For r>=7, M=1/sin(theta)<=(r-1)/3 by concavity
# on [0,pi/6]. For any fixed gap total N<=r-2,
# sum_{a=0}^N |P_a P_(N-a)| <= M^2*(r-1)/2 by Cauchy-Schwarz
# and sum_{k=1}^{r-1} sin^2(k theta)=(r-1)/2.
#
# For an indecomposable length L>=3 with k descents and inv=m+k:
# 2k<=L<=m+k+1, hence L<=2m+2, inv<=2m+1, L-2k<=m.
# The inversion-sequence count is <=binom(4m+3,2m+2) per length.
# Its scaled absolute weight is <=2^(L-2k)/q^m; a terminal block
# instead has exponent L-1-2k >=0 and the same majorant. Total bound
# at excess m is <=16*m*32^m before division by q^m.
assert small_cost[1]==5
def q_times_cost(Q):
    y=F(32,Q)
    return (5+F(small_cost[2],Q)+F(small_cost[3],Q**2)
            +16*Q*y**4*(4-3*y)/(1-y)**2)

# With C the absolute exceptional-block sum, after h>=1 insertions
# adjacent to an ordinary terminal singleton, two gaps cost at most
# (r-1)*M^2/2 jointly and each other free gap at most r*M. With an
# exceptional terminal block use M for the last constrained gap.
# Therefore |scaled G_n-P_(n-1)| <= ((r-1)*M^2/2+M)*C/(1-r*M*C).
# At a divider the normalized point multiplier is <=2, and the sum of
# the absolute line and plane multipliers is <=13*q^(3-r).
r0=41
Q=r0**3
K=q_times_cost(Q)
assert K<F(501,100)
def bound(r,K):
    # q>=r^3, M<=r/3, and C<=K/q. All terms below decrease with r.
    E=(K/18+K/(3*r**2))/(1-K/(3*r))
    assert 0<E<1
    return E,3*E+13*(F(1,3*r**5)+F(1,r**6))
E,err=bound(r0,F(501,100))
print("for r>=41, q>=r^3: q*C <=",K,"< 501/100")
print("uniform PG error <=",E,"full mixture error <=",err,"< 1:",err<1)
assert err<1

# Endpoint coefficients need not be estimated by a trigonometric
# limit: the constant is the absolute Mobius invariant of a geometric
# lattice; the top gamma coefficient is nonnegative by Theorem 4.9.
# The missing last root requires strict positivity of the latter.
# This follows by restriction monotonicity (Theorem 6.6) down to a
# basis B: the Boolean gamma polynomial has a strictly positive top
# coefficient (a permutation with stable descents of maximum size).
for r in range(5,20):
    n=(r-1)//2
    p=list(range(r))
    for j in range(n): p[2*j],p[2*j+1]=p[2*j+1],p[2*j]
    assert [i+1 for i in range(r-1) if p[i]>p[i+1]]==list(range(1,2*n,2))
    assert 2*n-1<=r-2
print("endpoint witness: decreasing adjacent pairs at positions 1,3,...,2d-1")
```
