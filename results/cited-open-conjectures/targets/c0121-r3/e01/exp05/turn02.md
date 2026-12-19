```python
from math import comb, factorial
from fractions import Fraction
import sympy as S

u1,u2,u3,u4,x,y,z = S.symbols("u1 u2 u3 u4 x y z", nonzero=True)
p26 = (u2*z + u3*x)/y
p06 = (u1*z + p26)/x
p28 = (p26 + u4*x)/z
p08 = (p06 + u4)/z
A = u1*(1+z)/x + u4*(1+x)/z + (1+x)*(1+z)*(u2/x+u3/z)/y
B = u2 + u3 + (u2*z+u3*x)/y
assert S.cancel(p06+p08+p26+p28-A) == 0  # (u1*u4)*p17
assert S.cancel(u2+u3+p26-B) == 0         # (u2*u3)*p35

# Rewrite the summand so all four binomial upper arguments are fixed on a slice.
m,b,s,j,k = S.symbols("m b s j k", integer=True, nonnegative=True)
ell = m+b-k
binom = S.binomial
old = binom(b,s)*binom(b-s,j)*binom(m+s,k-j)
new = (S.factorial(b)*S.factorial(m)/(S.factorial(k)*S.factorial(ell))
       *binom(m+s,m)*binom(k,j)*binom(ell,b-s-j))
ratio = S.combsimp((old/new).rewrite(S.factorial))
print("Ptolemy residuals: 0, 0; symbolic summand ratio on common support:",ratio)
assert ratio == 1

def C(n,k):
    return comb(n,k) if 0 <= k <= n else 0

def coefficient(a,b,K,P,s,R):
    k1,k2,k3,k4 = K
    m = a-k1-k4
    if sum(K) != a+b or min(K)<0 or m<0 or not 0<=s<=b:
        return 0
    A,D = a-k1,a-k4
    I,H = P+k1+k2,R+k4+m-k2
    lo = max(0,-H,b-s-k3,I-s-A)
    hi = min(k2,D-H,b-s,I-s)
    total = sum(C(k2,j)*C(D,H+j)*C(k3,b-s-j)*C(A,I-s-j)
                for j in range(lo,hi+1))
    v = Fraction(factorial(a)*factorial(b),factorial(k1)*factorial(k2)*factorial(k3)*factorial(k4))
    v *= C(m+s,m)*total
    assert v.denominator == 1
    return v.numerator

# Each binomial's lower index is affine in (P,s,R,j), with |j-slope|=1.
# Check the slopes symbolically for applying the paper's Lemma 3.5.
P,R,I0,H0,b = S.symbols("P R I0 H0 b", integer=True)
args = [j,H0+R+j,b-s-j,I0+P-s-j]
print("slopes in (P,s,R,j):",[tuple(t.diff(v) for v in (P,s,R,j)) for t in args])

for a,b,K,P,s,R in [(4,4,(1,3,3,1),0,2,0),(42,71,(9,47,45,12),2,35,-1)]:
    span = 2*(a+b)+1
    for d,name in enumerate(("x","s (reversed y)","z")):
        row = {}
        for q in range(-span,span+1):
            arg = [P,s,R]
            arg[d] = q
            c = coefficient(a,b,K,*arg)
            if c:
                row[q] = c
        assert row and max(row)-min(row)+1 == len(row)
        ratios = [Fraction(row[i]**2,row[i-1]*row[i+1]) for i in range(min(row)+1,max(row))]
        assert all(v >= 1 for v in ratios)
        if a==4:
            print("powers",(a,b),name,"support",(min(row),max(row)),"coefficients",list(row.values()))
        else:
            print("powers",(a,b),name,"support",(min(row),max(row)),"positive triples",len(ratios))
```
