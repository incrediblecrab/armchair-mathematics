```python
from fractions import Fraction as Q
from functools import cache
from itertools import combinations
from math import comb, prod

H = [Q(0)]
for j in range(1, 68):
    H.append(H[-1] + Q(1, j))

# The single double-jump term E can be kept rather than charged to W2.
# E/F(0) = (1/2)[X^-1] binom(X,2) prod_i(1+2/(X-N_i)).
# Only subsets of size at most three contribute at infinity.
def double_jump(N):
    return (sum(comb(n,2) for n in N)
            +sum(n+m-1 for n,m in combinations(N,2))+2*comb(len(N),3))

def direct_double_jump(N):
    return sum(comb(n,2)*prod(Q(n+2-m,n-m) for m in N if n!=m) for n in N)

checked=0
for r in range(1,8):
    for N in combinations(range(1,13),r):
        assert double_jump(N)==direct_double_jump(N)>=0
        checked+=1
print("signed double-jump sums checked against positive closed form:",checked)

# For M>=64 we have u=H_M-1>77/24 and h=H_(r-1)<=4u/3.
# Hence ins2>=Mu/3 and ins3>=Mu/5. With the partial-fraction
# collision bound h*W1 (not r*h*W1), the following margins suffice.
assert H[64]-1>Q(77,24)>3
print("M>=64 lower bounds: (ins3-1-4u-6h)/u, "
      "(ins2-u-h)/u, residual margin in units u^2:")
alpha=Q(64,5)-Q(1,3)-4-8
beta=Q(64,3)-1-Q(4,3)
margin=alpha*Q(64,3)-(Q(1,3)+Q(4,3)+Q(4,3)*Q(7,3))
assert min(alpha,beta,margin)>0
print(alpha,beta,margin)

# Positive E is not even needed in the sufficient test below.
# Keep the harmless -1 in a so the displayed large-M inequalities apply.
def passes(r,M):
    u,h,B=H[M]-1,H[r-1],comb(r,2)
    ins2=max(0,(M+1)*(H[M+1]-H[3])/2)
    ins3=max(0,(M+2)*(H[M+2]-H[5])/3)
    a=ins3+B-1-4*u-6*h
    b=comb(B,2)-3-B*(u+h)-u*h-h*(u+h)
    # Strictness gives a strictly positive cubic since W1>0 for M>=2.
    return a>=0 and a*ins2+b>0

exceptions={r:[m for m in range(r,64) if not passes(r,m)] for r in range(2,64)}
exceptions={r:ms for r,ms in exceptions.items() if ms}
print("remaining (r,first M,last M), contiguous ranges:")
for r,ms in exceptions.items():
    assert ms==list(range(r,max(ms)+1))
    print(r,min(ms),max(ms))

@cache
def entry(n):
    v=(1,0,0,0)
    for k in range(1,n+1):
        a,b,c,d=v
        m=n+1-k
        v=(m*a,m*b+k*a,m*c+k*b,m*d+k*c)
    return v

@cache
def direct(J):
    if not J: return (1,0,0,0)
    i=len(J)-1
    v=[0]*4
    for j,n in enumerate(J):
        a,b,c,d=entry(i+n)
        e,f,g,h=direct(J[:j]+J[j+1:])
        s=(-1)**(i-j)
        v[0]+=s*a*e
        v[1]+=s*(a*f+b*e)
        v[2]+=s*(a*g+b*f+c*e)
        v[3]+=s*(a*h+b*g+c*f+d*e)
    return tuple(v)

total=0
zeros=[]
for r,ms in exceptions.items():
    count=0
    least=None
    for m in ms:
        for x in combinations(range(m-1),r-1):
            J=x+(m-1,)
            c=direct(J)[3]
            if c<0:
                print("NEGATIVE VERIFIED:",tuple(range(r)),J,
                      "total degree:",sum(J)+comb(r,2),"coefficients:",direct(J))
                raise SystemExit
            if c==0: zeros.append(J)
            elif least is None or (c,J)<least: least=(c,J)
            count+=1
    print("order / explicit product determinants / least positive cubic and J:",r,count,least)
    total+=count
print("total exceptional minors checked:",total,"zero cubic only for:",zeros)
```
