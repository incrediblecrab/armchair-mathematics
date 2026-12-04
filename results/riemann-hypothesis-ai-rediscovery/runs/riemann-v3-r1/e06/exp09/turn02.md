```python
from fractions import Fraction as Q
from math import prod, factorial, isqrt
from sympy import bernoulli

def floor(x): return x.numerator // x.denominator
def ceil(x): return -floor(-x)
def lower(x, S): return Q(floor(x*S), S)
def upper(x, S): return Q(ceil(x*S), S)
def sqrtlo(x):
    return Q(isqrt(floor(x*10**24)), 10**12)
def sqrthi(x): return sqrtlo(x) + Q(1,10**12)

# Rigorous H^2 budget: 1 + integral_1^infty {x}^2 / x^2 dx.
K,J = 128,256
U = 1 + Q(1,3*K) + Q(sum(ceil(Q((3*h*h+3*h+1)*10**14,
                    3*J*(n*J+h)**2)) for n in range(1,K+1)
                    for h in range(J)),10**14)
print("U <=", upper(U,10**8))

def atan_bounds(k):
    z = sum(Q((-1)**i,(2*i+1)*k**(2*i+1)) for i in range(160))
    return z,z+Q(1,321*k**321)
a,b=atan_bounds(5); c,d=atan_bounds(239)
S=2**640
p=lower((2*(16*a-4*d))**2,S)
P=upper((2*(16*b-4*c))**2,S)

N=96
X=[1]+list(range(2,2*N+1,2))
Y=[(Q(1),Q(1))]
v=V=Q(1)
for j,x in enumerate(X[1:],1):
    v,V=lower(v*p,S),upper(V*P,S)
    m=abs(Q(bernoulli(x)))*Q(x-1,2*x*x*factorial(x))
    Y.append((lower(m*v,S),upper(m*V,S)))

# v_j = s/(s+x_j-1) B_j.  Partial fractions of v_j/s
# give d_j=(2x_j-1) sum_i R_ji F(1-1/x_i)/x_i.
D=[]
for j,x in enumerate(X):
    lo=hi=Q(0)
    for i,xi in enumerate(X[:j+1]):
        R=Q(prod(xi+y-1 for y in X[:j]),
            prod(xi-y for k,y in enumerate(X[:j+1]) if k!=i))
        l,h=Y[i]
        lo+=min(R*l,R*h); hi+=max(R*l,R*h)
    D.append((lower((2*x-1)*lo,10**15),upper((2*x-1)*hi,10**15)))
Elo=sum(max(l,-h,0)**2/Q(2*x-1) for x,(l,h) in zip(X,D))
print("squared residual <=",upper(U-Elo,10**8),
      "largest coeff width <=", upper(max(h-l for l,h in D),10**15))

def plus(z,w): return z[0]+w[0],z[1]+w[1]
def times(z,w): return z[0]*w[0]-z[1]*w[1],z[0]*w[1]+z[1]*w[0]
def recip(z):
    r=z[0]**2+z[1]**2
    return z[0]/r,-z[1]/r
def center_lower(sig,t):
    b,i=(Q(1),Q(0)),(Q(0),Q(0))
    for x,(l,h) in zip(X,D):
        den=recip((sig+x-1,t))
        v=times(times((sig,t),den),b)
        i=plus(i,(l*v[0],l*v[1]))
        b=times(b,times((sig-x,t),den))
    return sqrtlo(i[0]**2+i[1]**2)-sum(h-l for l,h in D)

def tile(L,H,T,Z):
    R=sqrthi(H*H+Z*Z)
    B,G,der=Q(1),Q(0),Q(0)
    for x,(l,h) in zip(X,D):
        den=(L+x-1)**2+T*T
        fac=min(1,sqrthi(1-(2*L-1)*(2*x-1)/((H+x-1)**2+Z*Z)))
        der+=max(abs(l),abs(h))*((x-1)*B/den+min(1,R/sqrtlo(den))*G)
        G=upper(G*fac+B*(2*x-1)/den,10**12)
        B=upper(B*fac,10**12)
    loss=der*sqrthi((H-L)**2+(Z-T)**2)/2
    err=R*B*sqrthi((U-Elo)/(2*L-1))
    val=center_lower((L+H)/2,(T+Z)/2)
    return floor((val-loss-err)*10**6)

margins=[tile(Q(7,8),Q(1),Q(16)+Q(j,8),Q(16)+Q(j+1,8))
         for j in range(16)]
print("tile lower margins times 10^6:",margins)
```
