```python
from fractions import Fraction as Q
from functools import cache
from math import comb, factorial, prod
import sympy as sp

# Prove the size-rate comparison with its diagonal endpoint for EVERY s,k:
#              L(s,k) >= L(k,k) = 2k-1.
# This would remove all unpaired splits globally, without assuming
# monotonicity at intermediate sizes. Also obtain a separate growing bound.
#
# Write a=s-k, T=f^(k,nu), and let p=f^(k+1,nu)/((s+1)T). The local
# branching rate g from turn 5 is averaged with weights T^2 to give L.
# Since s*f^(k-1,nu)>=T when width(nu)<k by up-branching,
# g >= (s+1)(1-p). The hook formula gives
#     p = prod_j q_j/(q_j+1), q_j=k-j+1+nu'_j, 1<=j<=k.
# The q_j majorize k-j+1+a/k (prefix sums, since nu'_j decrease).
# Concavity of log(x/(x+1)) and telescoping therefore give
#     p <= (1+a/k)/(k+1+a/k),  g >= (s+1)*k^2/(s+k^2).
# The latter increases with s. At a=k it exceeds 2k-3, and at
# a=k+3 it is >=2k-1 for k>=3. For k=2 use a>=6 instead.
x = sp.symbols("x")
def growth(s,k):
    return (s+1)*k**2/(s+k**2)
assert sp.factor(growth(2*x+3,x)-(2*x-1)) == (x-3)*(x-1)/(x**2+2*x+3)
assert growth(8,Q(2)) == 3

# At a<k the worst local shape is nu=(a). Indeed pushing a corner up
# and to the right increases its content c. It decreases the removal
# factor H=prod(1-1/(k-c)^2) and increases the addition factor
# prod(1+1/((k-c)*(k+2-c))). They enter g with opposite signs.
# For the extremal two-row shape the local excess simplifies as follows.
a = sp.symbols("a")
rem = (x+1)*(x-a)/(x-a+1)
add = (x+a+1)*(x-a+2)/((x+2)*(x-a+1))
assert sp.factor(x+a+rem-add-(2*x-1)
                 -a*((x+1)*(x-a)-3)/((x+2)*(x-a+1))) == 0
# This is nonnegative for k>=2 and 0<=a<k.

# The only remaining infinite bands are a=k+t, t=0,1,2. For k>=16,
# every good shape (width<k) has kH >= (k+1)/2*(1-3/(k-1)^2)>8:
# the worst contents occur at the packed shape (k-1,t+1), by the
# same corner moves. Since (s+1)p <= (2k+3)(2+2/k)/(k+2+2/k)<5,
# every good local rate exceeds 2k+3. Every bad one exceeds 2k-3.
assert Q(17,2)*(1-Q(3,15**2)) > 8
assert sp.factor(5*(x+2+2/x)-(2*x+3)*(2+2/x)) == (x**2+4)/x

# One good shape alone outweighs ALL bad shapes. Certify the three
# infinite weight comparisons by positive polynomial coefficients.
# For lambda=(k,k-b,c,e), the scaled dimension below is exactly
# (k+3)!*(k+2)!*f^lambda/(2k+t)! by the four-row hook formula.
def dim(b,c,e):
    lam = (x,x-b,c,e)
    return ((x+2 if b else 1)
            *prod(lam[i]-lam[j]+j-i for i in range(4) for j in range(i+1,4))
            / (factorial(c+1)*factorial(e)))

for t,bad in enumerate((((0,0),),((1,0),),((2,0),(1,1)))):
    excess = dim(1,t+1,0)**2 - sum(dim(0,c,e)**2 for c,e in bad)
    coeff = sp.Poly(excess.subs(x,x+16),x).all_coeffs()
    assert min(coeff)>0
    print("a=k+%d: good-minus-bad weight polynomial in k-16:"%t,
          len(coeff),"positive coefficients; constant =",coeff[-1])

@cache
def parts(n):
    if not n:
        return ((),)
    return tuple((i,)+u for i in range(1,n+1) for u in parts(n-i)
                 if not u or u[0]<=i)

@cache
def f(u):
    if not u:
        return 1
    return sum(f(u[:j]+((y-1,) if y>1 else ())+u[j+1:])
               for j,y in enumerate(u) if j+1==len(u) or u[j+1]<y)

@cache
def A(k,a):
    return sum(f((k,)+u)**2 for u in parts(a) if not u or u[0]<=k)

finite=[]
for k in range(2,16):
    for a0 in range(k,k+3+(k==2)):
        gap=Q(A(k,a0+1)-A(k-1,a0+1),A(k,a0))-(2*k-1)
        assert gap>0
        finite.append((gap,k,a0))
print("Exceptional small cases closed by exact RSK:",len(finite),
      "; least excess and (k,a):",min(finite))
# k=1 has L(s,1)=1 identically. Thus the global endpoint bound follows.

# Full-D consequences with v=m-1, w=n:
# (1) If j>v, L(w,j)>=2j-1>2v-1>=L(v,i). All unpaired terms
#     are strictly positive. For d>=2v the only other possibility is
#     i=j=v, also nonnegative by the new endpoint bound.
# (2) If q=d-v>=1, every supported large-row column j is >=q.
#     Hence (w+1)*q^2 >= (2v-1)*(w+q^2) also suffices for D>=0,
#     even below d=2v. This uses the pointwise hook bound on g only.
# Audit both consequences, and print a previously uncovered full D.
N,K=226,62
T=N+K-1
fac=[factorial(i) for i in range(T+1)]
sq,df=[],[]
for n in range(T+1):
    b=[comb(n,i) for i in range(n+1)]
    sq.append([z*z for z in b])
    df.append([(b[i]-(b[i-1] if i else 0))**2 for i in range(n//2+1)])
prev,cur=[1]+[0]*T,[1]*(T+1)
row=[[0]*(K+1) for _ in range(N+1)]
for n in range(1,N+1):
    row[n][1]=1
for k in range(1,K):
    hi=T-k
    nxt=fac[:k+2]+[0]*(hi-k-1)
    for n in range(k+2,hi+1):
        nxt[n]=(sum(c*cur[i]*cur[n+1-i] for i,c in enumerate(df[n]))
                -sum(sq[n][i]*prev[i]*nxt[n-i] for i in range(1,n+1)))
    for n in range(k+1,N+1):
        row[n][k+1]=nxt[n]-cur[n]
    prev,cur=cur,nxt

checked=equal=0
for s in range(1,N):
    for k in range(1,min(K,s)+1):
        den=row[s][k]
        num=row[s+1][k]-row[s][k-1]
        assert num >= (2*k-1)*den
        assert (s+k*k)*num >= (s+1)*k*k*den
        equal+=num==(2*k-1)*den
        checked+=1
print("Both global bounds checked on",checked,"Gessel entries; diagonal-bound equalities:",equal)

def full(v,w,d):
    return sum(row[v][i]*row[w+1][d-i]-row[v+1][i]*row[w][d-i]
               for i in range(max(1,d-w-1),min(v+1,d-1)+1))
p1=p2=0
for w in (48,100,150,201,225):
    for v in range(1,32):
        for d in range(3,min(v+w,K+1)+1):
            q=d-v
            if d>=2*v:
                p1+=1
            elif q>=1 and (w+1)*q*q>=(2*v-1)*(w+q*q):
                p2+=1
            else:
                continue
            assert full(v,w,d)>0
print("Positive full D in first region / additional second region:",p1,p2)
print("D(31,225,40) =",full(30,225,40),
      "; lower bound for every large-row rate:",growth(225,Q(10)),
      "; upper bound for every small-row rate:",59)
```
