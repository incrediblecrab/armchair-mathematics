```python
from functools import lru_cache
from math import comb

# At the same first site where the balanced hook bound B fails, compare
# the exact counts by also using balanced hooks for the two upper bounds.
# If d_lambda counts semistandard tableaux on [s], RSK gives
# sum f_lambda*d_lambda=s^n. The hook and Weyl formulas cancel to give
# f_lambda/d_lambda=n!*V_s/prod(lambda_i+s-i)!, maximized when balanced.
# Thus P_{n,s} <= s^n*f_bal/binom(s,n%s) = s^(2n)*exp(-F_s).
# q_k <= C_k = B_k*exp(-F_{k-1}-F_{k+1}).

T=10**24
def ceil(a,b): return -((-a)//b)
def add(a,b): return (a[0]+b[0],a[1]+b[1])
def sub(a,b): return (a[0]-b[1],a[1]-b[0])
def mul(a,k): return (k*a[0],k*a[1]) if k>=0 else (k*a[1],k*a[0])
def div(a,k): return (a[0]//k,ceil(a[1],k))

def twatanh(p,q):
    assert 0<=3*p<=q
    a,b=T*p//q,ceil(T*p,q)
    l=h=0
    for i in range(32):
        l+=a//(2*i+1); h+=ceil(b,2*i+1)
        a=a*p*p//(q*q); b=ceil(b*p*p,q*q)
    assert 2*T*9 < 8*65*3**65
    return 2*l,2*h+1

ln2=twatanh(1,3)
@lru_cache(maxsize=131072)
def logint(x):
    assert x>0
    e=x.bit_length()-1
    v=1<<e
    return add(mul(ln2,e),twatanh(x-v,x+v))

# 333/106 < pi < 355/113; Robbins/Stirling remainder in (0,1/(12x)).
c=(div(sub(logint(666),logint(106)),2)[0],
   div(sub(logint(710),logint(113)),2)[1])
@lru_cache(maxsize=65536)
def logfac(x):
    if x<=1:return (0,0)
    return add(sub(div(mul(logint(x),2*x+1),2),(x*T,x*T)),
               (c[0],c[1]+ceil(T,12*x)))

small=[(0,0)]
V=[(0,0)]
def extend(s):
    while len(small)<=s:
        j=len(small)
        small.append(add(small[-1],logint(j)))
        V.append(add(V[-1],small[j-1]))

@lru_cache(maxsize=4096)
def F(n,s):
    h,r=divmod(n,s)
    assert h>=s
    extend(s)
    J=s*(s-1)//2
    W=s*(s-1)*(s+1)//6+r*(2*s-r+1)//2
    # Sum log(ell_i!) = s log(h!) + (J+r)log h + sum c_j log(1+j/h).
    # In the last sum, sum c_j*j=W, 1<=j<=s. Bound log(1+x)
    # between x-x^2/2 and x, with rational endpoints.
    corr=((2*h-s)*W*T//(2*h*h),ceil(W*T,h))
    return add(sub(sub(mul(logint(s),n),logfac(n)),V[s]),
               add(mul(logfac(h),s),add(mul(logint(h),J+r),corr)))

def logB(n,s):
    r=n%s
    ld=sub(sub(small[s],small[r]),small[s-r])
    return add(mul(sub(logint(s*s-1),mul(logint(s),2)),2*n),
               mul(sub(F(n,s),ld),4))

cut=sub(logint(3),logint(8))
best_num,best_den=None,None
worst=None
selected={}
total=0
for m in range(8,128):
    n=m**6
    extend(m+1)
    assert logB(n,m)[1]<cut[0]
    for k in range(m+1,m*m+1):
        extend(k)
        b=logB(n,k)
        if b[1]<cut[0]: continue
        assert b[0]>cut[1],("ambiguous first site",m,k,b,cut)
        logC=sub(sub(b,F(n,k-1)),F(n,k+1))
        assert logC[1]<cut[0],("not protected",m,k,logC)
        # Exact integer lower bound on -log_2(C), not a floating estimate.
        bits=(-logC[1])//ln2[1]
        if worst is None or bits<worst[0]: worst=(bits,m,k)
        if m in (8,9,10,11,12,16,24,32,48,64,96,127):
            selected[m]=(k,bits)
        total+=1
        break
    else: raise AssertionError(("no boundary",m))
print("first B-inconclusive sites compared, m=8..127:",total)
print("m: (first k, certified q_k <= 2^-bits):",selected)
print("weakest binary exclusion (bits,m,k):",worst)

# Rational checks for the large-m estimate. Put J=k(k-1)/2, L=log(n/k²).
# If m>=128 and m<k<=m², L>=2log(128)>9 and log(n+1)<=4L.
from fractions import Fraction as Q
assert 2*logint(128)[0]>9*T
k=129
# F_k/(JL) <= 1 + log(1+k²/n)/L + (k²/J)/L + 8/k.
A=1+Q(1,128**2*9)+Q(2*k,9*(k-1))+Q(8,k)
assert A<Q(4,3)
# Neighboring F_{k+-1} >= (49/50)JL; log binom(k-1,r) <= JL/100.
assert 1-Q(2,k)>=Q(49,50) and 1-Q(2,k*9)>=Q(49,50)
assert Q(2,k*9)<Q(1,100)
# Transfer -2n log(1-1/(k-1)²) to k with multiplier at least 1-2/k.
coef=4*Q(4,3)-2*Q(49,50)-(1-Q(2,k))*4*(Q(49,50)-Q(1,100))
assert coef < -Q(2,5)
print("large-m rational constants: F upper multiplier <=",A,
      "; log(C)/(JL) upper multiplier <=",coef)
```
