```python
from fractions import Fraction as Q
from math import comb
from itertools import product

n = 8282
# At the last exact join every surviving label is constant on [3491,4791].
# Complement that central bit to zero. If any bit remains, let t be the
# largest occupied folded index and reflect, if needed, to make F(t)=1.
T = 3490
A = n - 2*T
assert n-T-1 == 4791 and A == 1302

# At each t use the cubic P(x)=(x+a)(x^2-(a+8)^2), a=n-2t.
# P(-a)=0 kills the reflected leading bit. At distance j the signed
# ratios on the two sides, apart from C(n,t-j)/C(n,t), are respectively
# (-1)^j (1-j/4)(1+j/a)(1+j/(a+4)) and
# -(-1)^j (1-j/4)(j/a)(1+j/(a+4)).
# The sign of each is independent of t, and each absolute ratio increases
# with t, including the binomial ratio. Thus T is the worst t.
def opposition(t):
    a = n-2*t
    def P(x):
        return (x+a)*(x*x-(a+8)**2)
    assert P(-a) == 0 and P(a) < 0
    weight = comb(n,t)
    lead = -P(a)*weight
    left = right = 0
    for j in range(1,t+1):
        weight, rem = divmod(weight*(t-j+1), n-t+j)
        assert rem == 0
        x = a+2*j
        sign = -1 if j&1 else 1
        l,r = sign*P(x), sign*P(-x)
        assert l == sign*8*(a+j)*(j-4)*(a+j+4)
        assert r == -sign*8*j*(j-4)*(a+j+4)
        left += weight*max(0,l)
        right += weight*max(0,r)
    assert weight == 1
    return left,right,lead

left,right,lead = opposition(T)
print("worst t, a:",T,A)
print("floor(10^12 * opposition / lead):",10**12*(left+right)//lead)
print("separate floors, left and right:",10**12*left//lead,10**12*right//lead)
print("strict integer inequality:",left+right < lead)

# Independent small-rational certificate, not requiring large binomials.
# By Bernoulli's inequality the primary magnitude is <= |1-j/4| b^j.
# The reflected magnitude is <= j/a times this. Primary opposition is
# possible at j=1,3 and even j>=6; reflected at j=2 and odd j>=5.
b0 = Q(T,n-T+1)*(1+Q(1,A))*(1+Q(1,A+4))
b = Q(73,100)
assert b0 <= b
primary = (3*b+b**3)/4 + b**6/(2*(1-b*b)**2)
# Enlarge the reflected tail to all j>=5; sum j(j-4)b^j/4 exactly.
reflected = (b*b+b**5*(5-3*b)/(4*(1-b)**3))/A
bound = primary+reflected
print("exact b0:",b0,"<=",b)
print("uniform rational opposition bound:",bound,"< 1:",bound < 1)
assert Q(left+right,lead) <= bound < 1

labs = [(a,h,b,c) for a,h,b,c in product(range(2), range(2), (-1,0,1), range(2))
        if all((a ^ (h*i))+b in (0,1) for i in range(2))]
print("constant-compatible labels:",[L for L in labs if L[1:3]==(0,0) and L[0]==L[3]])
print("other labels excluded:",sum(not (h==b==0 and a==c) for a,h,b,c in labs))
```
