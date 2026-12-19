```python
from fractions import Fraction as F
from functools import cache
from itertools import combinations
from math import comb, factorial

# Rank 2: turn the grouped quartic test into a finite certificate for
# *all* column pairs, not just for a selection of large max N_i.
@cache
def H(n):
    return sum((F(1,k) for k in range(1,n+1)), F(0))

def growth(M,L):
    return max(0,F(M+L,L+1)*(H(M+L)-H(2*L+1)))

def margins(M):
    U=H(M)-1
    s3=growth(M,3)-6*U
    s2=s3*growth(M,2)-(U**2+5*U+3)
    s1=s2*growth(M,1)-(F(3,2)+U/2+U**2/2+U**3/6)
    return s3,s2,s1

# beta[n,d](p) = w[n,d](p)/(n-1)!. Store Taylor coefficients at p=1.
# w[n,d](1) is log-concave in d: its generating polynomial evolves by
# A -> (1+x)(n+x*d/dx)A, preserving real nonpositive roots.
# The recurrence and log-concavity imply beta[m,d]/beta[n,d] is
# nondecreasing in d for m>n (cross multiply to allow zeros).
MAX=70
zero=(F(0),)*4
unit=(F(1),)+zero[1:]
def linear(v,a,b):
    return tuple(a*v[k]+(b*v[k-1] if k else 0) for k in range(4))
def plus(v,w):
    return tuple(a+b for a,b in zip(v,w))
def times(v,w):
    return tuple(sum(v[i]*w[k-i] for i in range(k+1)) for k in range(4))
beta={1:[unit]+[zero]*4}
for n in range(1,MAX):
    nxt=[]
    for d in range(5):
        v=linear(beta[n][d],1+F(d,n),F(d,n))
        if d:
            v=plus(v,linear(beta[n][d-1],1+F(d-1,n),F(d-1,n)))
        nxt.append(v)
    beta[n+1]=nxt

def layer(n,m,L):
    v=zero
    for i in range(L+1):
        j=L-i
        t=times(beta[n][i],beta[m][j])
        slope=F(j-i,m-n)
        v=plus(v,linear(t,1+slope,slope))
    return v

# For i<j, pair assignments (i,j) and (j,i). Write their weights at
# p=1 as b+ >= b-, and z=(j-i)/(m-n). Their ratios are R=1+z,1-z.
# Consequently sum b <= W_L, sum b*|R| <= L*W_L,
# sum b*R' = W_L-sum b, and sum b*(R')^- <= (L/2)*W_L.
# On any path allocation of L jumps, its kth Taylor coefficient in p
# is between 0 and b*(L*U)^k/k!, U=H_m-1: the differentiated factors
# have logarithmic slopes d/(h+d), summing to at most L*U.
# For L=1 all R >= 0. These estimates give the one-sided bounds below.
@cache
def f(n):
    v=[1,0,0,0,0]
    for h in range(1,n+1):
        a=n+1-h
        v=[a*v[k]+(h*v[k-1] if k else 0) for k in range(5)]
    return v

def direct(n,m):
    return sum(f(n-1)[k]*f(m)[4-k]-f(m-1)[k]*f(n)[4-k]
               for k in range(5))

def ratio(n,m,s):
    return 1+F(s,n-m)
def a(n):
    return n*(H(n)-1)

def mixed(n,m):
    # The residue identity from turn 2, specialized to r=2.
    x,y=n-1,m-1
    E=F(x*x+y*y+3*(x+y),2)+1
    R=sum(F(11*z**3+42*z**2+31*z,24)*ratio(i,j,3)
          for i,j,z in ((n,m,x),(m,n,y)))
    C=sum(a(i)*(ratio(i,j,1)*(E+i+1)-(i+1)*ratio(i,j,2))
          for i,j in ((n,m),(m,n)))
    C+=5*E-x-y-1-R
    low=F(9+5*(x+y)+27*(x*x+y*y)+75*x*y+
          7*(x**3+y**3)+18*x*y*(x+y),24)
    assert C>=low>0
    return C

failedM=[m for m in range(2,64) if min(margins(m))<0]
print("rank-2 M where growth margins alone do not certify:",failedM)

# For M>=64: U>=H_64-1>2*(H_7-1) and U>2, so Q_L>=M*U/(2*(L+1)).
# Thus s3>=2U; s2>16U^2; s1>0. This needs no extrapolation from data.
assert H(64)-1 > 2*(H(7)-1) > 2
print("uniform tail M>=64: s3>=2U, s2>16U^2, s1>0")

count=exceptional=0
least=least_exception=None
der_slack=[None]*5
for n,m in combinations(range(1,MAX+1),2):
    if n+m-1<8:
        continue
    U=H(m)-1
    W=[layer(n,m,L) for L in range(5)]
    w1,w2,w3,w4=[W[L][0] for L in range(1,5)]
    D1=W[1][1]+W[1][2]-W[1][3]-F(3,2)*w1
    D2=-W[2][1]+W[2][2]-2*w2
    D3=w3-W[3][1]
    slack=(D1+(F(3,2)+U/2+U**2/2+U**3/6)*w1,
           D2+(U**2+5*U+3)*w2,D3+6*U*w3,
           w4-growth(m,3)*w3,w3-growth(m,2)*w2)
    assert min(slack)>=0 and w2>=growth(m,1)*w1,(n,m,slack)
    der_slack=[min(s or (v,(n,m)),(v,(n,m))) for s,v in zip(der_slack,slack)]
    W0=(m-n)*factorial(n-1)*factorial(m-1)
    c=direct(n,m)
    assert W0*(mixed(n,m)+D1+D2+D3+w4)==c,(n,m,c)
    if c<=0:
        print("NONPOSITIVE FULL", "I=(0,1)", "J=",(n-1,m-1),
              "D=",n+m-1,"[a^4 b^(D-4)]=",c,flush=True)
    count+=1
    least=min(least or (c,n,m),(c,n,m))
    if m in failedM:
        exceptional+=1
        least_exception=min(least_exception or (c,n,m),(c,n,m))
print("grouped vs direct quartics checked",count,"least (c4,N1,N2)",least)
print("finite exceptions checked",exceptional,"least",least_exception)
print("least one-sided slacks (W0-normalized)",der_slack)
```
