```python
from fractions import Fraction as Q
from math import factorial
from sympy import ZZ
from sympy.polys.rings import ring

# Sharpen the uniform size-L proof, and use the exact rate decomposition
# to put a polynomial upper bound on the size of any counterexample at
# fixed degree OR fixed smaller permutation size.
#
# F_k(s)=E|tr U(k)|^(2s), A_k=F_k-F_{k-1}. In Weyl integration, adding
# the kth eigenangle to U(k-1) contributes |prod(z-z_j)|^2/k. Rotate so
# r=sum z_j>=0. For every polynomial p, Cauchy-Schwarz on its coefficients
# gives integral_circle |p|^2 >= (1-rho^2)|p(rho)|^2, 0<rho<1.
# Use p(z)=(r+z)^s prod(z-z_j), rho=1/2, and r<=k-1. This gives
# F_k(s) >= 3/(k*4^k) * (1+1/(2(k-1)))^(2s) * F_{k-1}(s).
#
# For J_k(s)=E[(XY)^s(X-Y)^2]/2 multiply p by
# q(z)=z*(X-1-r^2)-r*(1+z^2). On the circle |q|=|X-|r+z|^2|.
# The values of q(rho)/rho at 1/2 and 2/3 differ by r/3, so at one
# point |q(rho)|>=r/12. At both points 1-rho^2>=1/2, |rho-z_j|>=1/3.
# Restrict to r>=1/2; this retains >=F_{k-1}(s)/2 for s>=1. Consequently
# J_k(s) >= (1+1/(2(k-1)))^(2s)*F_k(s)*F_{k-1}(s)/(4608*k*9^(k-1)).
def jc(k):
    return 4608*k*9**(k-1)

# By Bernoulli the growth factor is >=2^(s/(k-1)).
# For k>=20, 3*4608*k^5*9^(k-1)<2^(5k) by induction.
assert 3*4608*20**5*9**19 < 2**100 and 9*21**5 < 32*20**5
# Thus J_k > (2*k^4+k^2) F_k F_{k-1} once s>=5k(k-1).
# As in turn 9 this pays for all negative terms both in the log-convexity
# minor of A_k and in the size-L minor. For k<20 use the certified strips.
#
# For TP2 and column-L put s0=k^2(k-1)/2. The frame bound from turn 9
# gives F_k(s+1)/F_k(s)>=(k-1)^2+1 for s>=s0, exactly equal on the
# bound at s0. Since F_{k-1}(s+1)<=(k-1)^2*F_{k-1}(s) and
# A_{k-1}(s)<F_k(s), this implies L(s,k)>(k-1)^2.
# R_{k-1}<= (k-1)^2 there by eventual log-convexity and the exponential
# upper bound; s0 is already past its log-convexity threshold (use the
# fixed-column certificates for k<=20). Both adjacent comparisons follow.
def sep(k):
    return k*k*(k-1)//2

for k in range(2,101):
    assert Q(k*k*(sep(k)+1), sep(k)+k*k) == (k-1)**2+1

# Full coefficient: v=m-1,w=n,k=d-1>=2. For every 2<=j<=k, the first
# moment comparison above gives F_{j-1}(w)/F_j(w)<=E=1/(3*4^(v+1))
# when w>=cut(v,k). Thus A_k(w)>=(1-E)*F_k(w), and for i>=2
# A_{k+1-i}(w)<=E^(i-1)*F_k(w). In the rate decomposition, all losses
# from i>=2 total at most sum_i A_i(v+1)*A_{k+1-i}(w):
# B(v,i)<=A_i(v+1), B(w,j)>=0 by the branching endpoint bound.
# Encoding both transposed RSK tableaux by row indices gives
# A_i(v+1)<=i^(2(v+1))<=4^((v+1)(i-1)). The geometric sum of all
# losses is <F_k(w)/2. The i=1 term ALONE contributes
# A_k(w)*(L(w,k)-1)>=(2k-2)*A_k(w)>F_k(w)/2.
def cut(v,k):
    return (k-1)*(2*k+2*v+2+(k-1).bit_length())

# Therefore any negative D must simultaneously have
# v<5k(k-1) (symmetric convex pairing otherwise), w<cut(v,k), and
# d<2v (turn 11). In particular w<16*v^2: at n>=16*(m-1)^2
# EVERY coefficient is nonnegative, uniformly in m, not just fixed d.
for v in range(2,501):
    assert cut(v,2*v-2) < 16*v*v

# Audit the moment estimates, adjacent tests, and full-D domination
# independently against exact Gessel coefficients.
K=8
N=max(cut(3*K,K),5*K*(K-1),sep(K))+5
rg,y,z=ring("y,z",ZZ)
e=[rg.one,z]
for j in range(1,K-1):
    e.append(e[j-1]-j*y*e[j])
prev,cur=[rg.one]*K,e
det=[rg.one,rg.one]
for j in range(1,K):
    nxt=[(cur[t]**2-cur[abs(t-1)]*cur[t+1]).exquo(prev[t])
         for t in range(K-j)]
    det.append(nxt[0])
    prev,cur=cur,nxt

F=[[1]+[0]*N]
for k in range(1,K+1):
    coeff={}
    for (p,l),c in det[k].items():
        coeff.setdefault(p,[]).append((l,int(c)))
    pm=max(coeff)
    h=[[1]+[0]*k]
    for r in range(1,2*N+pm+1):
        u=h[-1]
        h.append([(2*r*(l*u[l-1]+((k-l)*u[l+1] if l<k else 0)))//(r+l)
                  if r%2==l%2 else 0 for l in range(k+1)])
    fs=[]
    central=1
    for s in range(N+1):
        num,den=0,central
        for p in range(pm+1):
            if p:
                num*=2*s+p
                den*=2*s+p
            num+=sum(c*h[2*s+p][l] for l,c in coeff.get(p,()))
        q,r=divmod(num,den)
        assert not r
        fs.append(q)
        central=central*(4*s+2)//(s+1)
    assert fs[:k+1]==[factorial(s) for s in range(k+1)]
    F.append(fs)

A=[F[0]]+[[x-y for x,y in zip(F[k],F[k-1])] for k in range(1,K+1)]
def B(s,k):
    return A[k][s+1]-A[k-1][s]

mom=size=tp=col=full=0
worst=None
for k in range(2,K+1):
    f,p=F[k],F[k-1]
    aa,bb=(2*k-1)**2,(2*k-2)**2
    num,den=aa,bb
    for s in range(1,N-1):
        assert k*4**k*den*f[s] >= 3*num*p[s]
        J=f[s]*f[s+2]-f[s+1]**2
        assert jc(k)*den*J >= num*f[s]*p[s]
        mom+=1
        if s>=5*k*(k-1):
            assert B(s+1,k)*A[k][s] > B(s,k)*A[k][s+1]
            assert A[k][s]*A[k][s+2] > A[k][s+1]**2
            size+=1
        if s>=sep(k):
            assert B(s,k)>(k-1)**2*A[k][s]
            assert A[k][s+1]*A[k-1][s]>A[k-1][s+1]*A[k][s]
            assert B(s,k)*A[k-1][s]>B(s,k-1)*A[k][s]
            tp+=1
            col+=1
        num*=aa
        den*=bb
    for v in range(1,3*k+1):
        for w in (cut(v,k),cut(v,k)+3):
            assert all(3*4**(v+1)*F[j-1][w]<=F[j][w] for j in range(2,k+1))
            gain=B(w,k)-A[k][w]
            losses=sum(A[i][v+1]*A[k+1-i][w] for i in range(2,k+1))
            D=sum(A[i][v]*A[k+1-i][w+1]-A[i][v+1]*A[k+1-i][w]
                  for i in range(1,k+1))
            assert 2*losses<F[k][w] and D>=gain-losses>0
            frac=Q(gain-losses,F[k][w])
            if worst is None or frac<worst[0]:
                worst=(frac,v,w,k)
            full+=1
print("Exact checks per moment bound:",mom,
      "; quadratic size-L/log-convexity:",size,"; TP2:",tp,"; column-L:",col)
print("Strictly positive full convolutions at/above the new cutoff:",full)
print("Least normalized gain-minus-loss lower bound, floored to millionths:",
      worst[0]*10**6//1,"at (v,w,k) =",worst[1:])
print("First open degree d=22, m=30: positivity for every n >=",cut(29,21))
```
