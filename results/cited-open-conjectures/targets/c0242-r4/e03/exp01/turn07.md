```python
from fractions import Fraction as Q
from math import comb, factorial, isqrt
from collections import Counter
import sympy as sp

# Complete the three-adjacent-pair subfamily (1,d,1,e,1) without a span cutoff.
# Write N=n+1, k=t+1, y=2*k-N for the pair of weights t,t+1.
N,y,S = sp.symbols("N y S")
pair = [sp.expand(((N+y)*(y-1)**j-(N-y)*(y+1)**j)/2) for j in range(4)]
mu = (1,0,N,0,3*N**2-2*N)
def mean(f):
    return sp.expand(sum(coef*mu[j] for (j,),coef in sp.Poly(f,y).terms()))
assert all(mean(f)==0 for f in pair)
assert [sp.Poly(f,y).LC() for f in pair]==[1]*4
# Thus signed C(N,k) at the three nodes, after normalizing by their sum,
# integrate mu exactly. Their sum cannot vanish (three-node Vandermonde).
v = [1,y,y**2-N]
gram = sp.Matrix([[mean(a*b) for b in v] for a in v])
assert gram==sp.diag(1,N,2*N*(N-1))
# The square evaluation matrix is invertible. From V diag(lambda) V^T
# = gram, the weights are 1/(v^T gram^{-1} v), in particular positive.
D = y**4-2*y**2+3*N**2-2*N
assert sp.cancel((sp.Matrix(v).T*gram.inv()*sp.Matrix(v))[0]*2*N*(N-1)-D)==0
# Consequently G(y)=C(N,(N+y)/2)*D(y) is equal at all three nodes.
# The monic node cubic is orthogonal to 1,y. S is the sum of its roots.
cubic = y**3-S*y**2+(2-3*N)*y+N*S
assert mean(cubic)==mean(y*cubic)==0
sfun = y-2*(N-1)*y/(y**2-N)
assert sp.cancel(cubic-(sfun-S)*(y**2-N))==0
assert sp.cancel(sp.diff(sfun,y)-D/(y**2-N)**2)==0
step = (N-y)*D.subs(y,y+2)-(N+y+2)*D
assert sp.expand(step + 2*(y+1)*((y+1)**2-(N-1))*((y+1)**2-(3*N+1)))==0
print("pair moment polynomials:",pair)
print("quadrature denominator:",D,"; node cubic:",cubic)
print("sign numerator for G(y+2)-G(y):",sp.factor(step))

# Reflect to S>=0. The increasing function sfun(y) takes the value S
# once in each interval cut out by +/-sqrt(N). Comparing with S=0 gives
# sqrt(N)<|a|<=sqrt(3N-2), 0<=b<sqrt(N), c>=sqrt(3N-2).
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
print("6 <= N < 8192:",dict(stats),"direct hits:",hits)

# Uniform score bounds for N>=8192. x=y/sqrt(N), eps=N mod 2.
# log(C(N,(N+y)/2)/C(N,(N+eps)/2)) = -2 sum atanh(z/(N+1))
# for z=eps+1,eps+3,...,y-1. Bound t<=atanh(t)<=t/(1-t*t).
# For 0<=x<=3 the log differs from -x*x/2 by less than 1/200.
err = Q(1,200)
assert Q(9,2)*9/(N0-9)<err and Q(10,2*(N0+1))<err
# D/N^2=3+x^4-(2+2*x^2)/N. Hence the normalized score
# G/(C(N,(N+eps)/2)*N^2) lies between .99*f(x) and 1.01*f(x),
# where f(x)=(3+x^4)*exp(-x^2/2).
lower,upper = Q(99,100),Q(101,100)
assert (1-err)*(1-Q(20,3*N0))>lower and 1/(1-err)<upper
x = sp.symbols("x")
assert sp.expand(4*x**3-x*(3+x**4)+x*(x**2-1)*(x**2-3))==0
# f increases on [1,sqrt(3)] and decreases above sqrt(3).
def exp_lo(t):
    return sum(t**k/factorial(k) for k in range(9))
R = Q(9,4)
# If c/sqrt(N)<=R, monotonicity of sfun bounds S from above at R,
# while S(b)>=(3-2/N)*b. Thus b/sqrt(N)<2/5.
bmax = R*(1-2*(1-Q(1,N0))/(R*R-1))/(3-Q(2,N0))
assert bmax<Q(2,5)
central_lo = lower*3*(1-Q(2,5)**2/2)
near_hi = upper*12/exp_lo(Q(3,2))
assert central_lo>Q(271,100)>near_hi
# Otherwise compare c with the first parity-allowed y>=R*sqrt(N).
# It is below 3*sqrt(N), and all further steps decrease G by the
# exact step identity. Its normalized score is <=1.01*f(R).
assert R+Q(2,isqrt(N0))<3 and (R*R-3)*N0>1
far_hi = upper*(3+R**4)/exp_lo(R**2/2)
near_lo = lower*4*sum((-Q(1,2))**k/factorial(k) for k in range(4))
assert near_lo>Q(239,100)>far_hi
print("N >= 8192, c <= (9/4)sqrt(N): normalized G(b) >=",central_lo,
      "> 271/100 >",near_hi,">= normalized G(a)")
print("N >= 8192, c >= (9/4)sqrt(N): normalized G(a) >=",near_lo,
      "> 239/100 >",far_hi,">= normalized G(c)")
print("Thus no untested spans or dimensions remain for three adjacent pairs.")
```
