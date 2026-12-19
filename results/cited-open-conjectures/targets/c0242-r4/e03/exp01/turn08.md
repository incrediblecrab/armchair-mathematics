```python
from fractions import Fraction as Q
from math import comb, factorial, isqrt
from collections import Counter
import sympy as sp

N, y, S = sp.symbols("N y S")
pair = [sp.expand(((N+y)*(y-1)**j-(N-y)*(y+1)**j)/2) for j in range(4)]
mu = (1, 0, N, 0, 3*N**2-2*N)

def mean(f):
    return sp.expand(sum(coef*mu[j] for (j,),coef in sp.Poly(f,y).terms()))

assert all(mean(f)==0 for f in pair)
assert [sp.Poly(f,y).degree() for f in pair]==[1,2,3,4]
assert [sp.Poly(f,y).LC() for f in pair]==[1]*4
basis = sp.Matrix([1,y,y**2-N])
gram = sp.Matrix([[mean(a*b) for b in basis] for a in basis])
# Compare polynomial values, not the expression trees 2*N**2-2*N and 2*N*(N-1).
assert (gram-sp.diag(1,N,2*N*(N-1))).applyfunc(sp.expand)==sp.zeros(3)
D = y**4-2*y**2+3*N**2-2*N
assert sp.cancel((basis.T*gram.inv()*basis)[0]*2*N*(N-1)-D)==0
cubic = y**3-S*y**2+(2-3*N)*y+N*S
assert mean(cubic)==mean(y*cubic)==0
sfun = y-2*(N-1)*y/(y**2-N)
assert sp.cancel(cubic-(sfun-S)*(y**2-N))==0
assert sp.cancel(sp.diff(sfun,y)-D/(y**2-N)**2)==0
step = (N-y)*D.subs(y,y+2)-(N+y+2)*D
assert sp.expand(step + 2*(y+1)*((y+1)**2-(N-1))*((y+1)**2-(3*N+1)))==0
print("pair tests:",pair)
print("quadrature denominator:",D,"; node cubic:",cubic)
print("score step numerator:",sp.factor(step),flush=True)

# For pair starts t take N=n+1, k=t+1, y=2*k-N. The four tests determine
# moments of the three signed weights (-1)^t*C(N,k) up to a common scale.
# Their sum is nonzero by Vandermonde. The square Gram identity forces
# normalized weights 2*N*(N-1)/D(y), so G(y)=C(N,k)*D(y) must be constant.
# Reflect so S>=0. On each branch sfun is strictly increasing, giving
# sqrt(N)<|a|<=sqrt(3*N-2), 0<=b<sqrt(N), c>=sqrt(3*N-2).
N0 = 8192
p = 65537
assert sp.isprime(p) and p>N0
fac = [1]*N0
for k in range(1,N0):
    fac[k] = fac[k-1]*k%p
invfac = [pow(v,-1,p) for v in fac]
stats = Counter()
hits = []
for m in range(6,N0):
    def score(y):
        k = (m+y)//2
        return (y**4-2*y*y+3*m*m-2*m)*invfac[k]*invfac[m-k]%p
    def full(y):
        return comb(m,(m+y)//2)*(y**4-2*y*y+3*m*m-2*m)
    inner = {}
    for b in range(m%2,isqrt(m-1)+1,2):
        inner.setdefault(score(b),[]).append(b)
    lo = isqrt(m)+1
    for mag in range(lo+(m-lo)%2,isqrt(3*m-2)+1,2):
        a = -mag
        for b in inner.get(score(mag),()):
            stats["near roots passing mod 65537"] += 1
            q,r = divmod(2-3*m-a*b,a+b)
            if r or not (b+4<=q<=m-2) or (q-m)%2 or b-a<4 or m+a<2:
                continue
            c = q
            if a+b+c<0 or a*b*c!=-m*(a+b+c):
                continue
            stats["integer cubic triples"] += 1
            if not full(a)==full(b)==full(c):
                continue
            ks = [(m+z)//2 for z in (a,b,c)]
            K = tuple(i for k in ks for i in (k-1,k))
            n = m-1
            M = tuple(sum((-1)**i*comb(n,i)*(2*i-n)**j for i in K) for j in range(4))
            if M==(0,0,0,0):
                hits.append((n,K,M))
print("6 <= N < 8192:",dict(stats),"direct hits:",hits,flush=True)

# For x=|y|/sqrt(N)<=3 the log central-binomial ratio is
# -2*sum atanh(z/(N+1)), z=eps+1,eps+3,...,|y|-1, eps=N mod 2.
# The displayed errors bound it about -x^2/2 using t<=atanh(t)<=t/(1-t^2).
err = Q(1,200)
assert Q(9,2)*9/(N0-9)<err and Q(10,2*(N0+1))<err
lower,upper = Q(99,100),Q(101,100)
assert (1-err)*(1-Q(20,3*N0))>lower and 1/(1-err)<upper
# Thus normalized G is between lower*f(x) and upper*f(x),
# f(x)=(3+x^4)*exp(-x^2/2).
x = sp.symbols("x")
assert sp.expand(4*x**3-x*(3+x**4)+x*(x**2-1)*(x**2-3))==0
def exp_lo(t):
    return sum(t**k/factorial(k) for k in range(9))
R = Q(9,4)
# If c/sqrt(N)<=R, S=sfun(c)<=sfun(R*sqrt(N)) whereas
# S=sfun(b)>=(3-2/N)*b. This puts b below (2/5)*sqrt(N).
bmax = R*(1-2*(1-Q(1,N0))/(R*R-1))/(3-Q(2,N0))
assert bmax<Q(2,5)
central_lo = lower*3*(1-Q(2,5)**2/2)
near_hi = upper*12/exp_lo(Q(3,2))
assert central_lo>Q(271,100)>near_hi
# Otherwise compare c with the first parity-allowed y>=R*sqrt(N).
# From this y onward the exact step numerator is negative.
assert R+Q(2,isqrt(N0))<3 and (R*R-3)*N0>1
far_hi = upper*(3+R**4)/exp_lo(R**2/2)
near_lo = lower*4*sum((-Q(1,2))**k/factorial(k) for k in range(4))
assert near_lo>Q(239,100)>far_hi
print("N >= 8192, c <= (9/4)sqrt(N): normalized G(b) >=",central_lo,
      "> 271/100 >",near_hi,">= normalized G(a)")
print("N >= 8192, c >= (9/4)sqrt(N): normalized G(a) >=",near_lo,
      "> 239/100 >",far_hi,">= normalized G(c)")
print("No remaining spans or dimensions for the six weights forming three disjoint adjacent pairs.")
```
