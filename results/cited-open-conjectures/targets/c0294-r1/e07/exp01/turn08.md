```python
from fractions import Fraction as F
from functools import cache
from math import comb
from sympy import symbols, Poly, expand

# Compress the 620-case replay into an analytic certificate and five
# small cases. Use both the missing within-class edges and the fixed
# total score, even in the continuous (unrounded) bound.
x,y = symbols("x y")

def positive(P):
    coeffs = Poly(expand(P), x, y).coeffs()
    assert all(v >= 0 for v in coeffs) and min(coeffs) > 0, (P, coeffs)
    return min(coeffs)

def rectangle(c,k,t0,label):
    n,m = c*k,(c-1)*k
    a = (c-3)*k+2
    b = (m+1)/2
    # S >= F(t) = n*t*(a-(1-1/c)*t)^2/(4*(n-t)).
    # The derivative has the sign of a*n - 3*q*n*t + 2*q*t^2,
    # q=1-1/c, since the unsquared deficit is positive. That sign
    # polynomial decreases on [0,n/2]; hence the minimum is at an end.
    assert positive(2*(c*a-(c-1)*b)) > 0
    for t in (t0,b):
        P = 8*(8*t*(c*a-(c-1)*t)**2-9*m*(n-t)*c**2)
        print(label,"endpoint",t,"9A/8 certificate: constant",
              expand(P).subs({x:0,y:0}),"least nonzero coefficient",positive(P))

rectangle(7+x,2+y,4,"c>=7,k>=2")
assert positive(24*(7+x-3)**2-9*(7+x)*(7+x-1)) > 0  # t=3
rectangle(6,7+y,4,"c=6,k>=7")
rectangle(5,40+y,7,"c=5,k>=40")

def prob_rectangle(c,k,z,offset):
    # The exceptional sizes force a semidegree <= k+offset.
    base=(1+z)/2
    p=2*c*k*z**(-offset)*(base**(c-1)/z)**k
    rc=F(c+1,c)*base**k
    rk=F(k+1,k)*base**(c-1)/z
    assert max(rc,rk)<1 and p<F(1,9)
    print("exception probability at", (c,k), "threshold k%+d"%offset,
          "p <=",p,"< 1/9; growth ratios <=",rc,rk)

prob_rectangle(8,2,F(1,8),-1)
prob_rectangle(7,3,F(1,8),-1)
prob_rectangle(6,7,F(1,4),0)
prob_rectangle(5,40,F(1,3),1)

@cache
def tail(m,h):
    fair=F(sum(comb(m,j) for j in range(h+1)),2**m)
    for o in range(h+1):
        for f in range(1,m-o+1):
            a,b=m-2*o,2*f
            if 0<a<b:
                num=sum(comb(f,j)*a**j*(b-a)**(f-j)
                        for j in range(min(h-o,f)+1))
                assert num*fair.denominator <= b**f*fair.numerator
    return fair

p=28*tail(12,1)
assert p<F(1,9)
print("remaining (7,2) singleton bound",p)

def sq4(n,z,m):
    q,j=divmod(z,n)
    return (n-j)*(2*q-m)**2+j*(2*q+2-m)**2

def layers(c,k,exact):
    n,m,s=c*k,(c-1)*k,k-1
    A=F(n*m,4)
    rows=[]
    for t in (1,*range(3,(n-s)//2+1)):
        q,j=divmod(t,c)
        missing=(c-j)*comb(q,2)+j*comb(q+1,2)
        cap=comb(t,2)+s*t-missing
        score=min(F(sq4(t,z,m)+sq4(n-t,n*m//2-z,m),4)
                  for z in {min(cap,t*m//2),min(cap,(t*m+1)//2)})
        rows.append((score,cap//t))
    scores=sorted({d for d,h in rows})
    lb=scores[0]
    steps=[]
    for a,b in zip(scores,scores[1:]):
        if lb>A:
            break
        h=max(h for d,h in rows if d<b)
        if 2*h>=m:
            break
        if exact:
            if 2*n*sum(comb(m,j) for j in range(h+1))>=2**m:
                break
            p=2*n*tail(m,h)
        else:
            p=2*n*F(m**m,2**m*h**h*(m-h)**(m-h))
        if p>=1:
            break
        lb+=(b-a)*(1-p)
        steps.append((b,h,p))
    return A,scores[0],steps,lb-A

for k in range(2,7):
    A,B,steps,gap=layers(6,k,True)
    assert gap>0
    print("(6,%d)"%k,"A,B:",A,B,"layers (D,h,p):",
          [(str(d),h,str(p)) for d,h,p in steps],"margin",gap)

# Complete the larger-k c=5 connectivity check beyond the research
# log's cycle-only cutoff. No reliance on an earlier Hamiltonicity bound.
cheap,hard,failed=[],[],[]
for k in range(15,40):
    gap=layers(5,k,False)[-1]
    if gap>0:
        cheap.append((gap,k))
    else:
        gap=layers(5,k,True)[-1]
        (hard if gap>0 else failed).append((gap,k))
print("c=5, 15..39: Chernoff passes",[k for g,k in cheap],
      "exact-tail passes",[k for g,k in hard],"uncertified",[k for g,k in failed])
```
