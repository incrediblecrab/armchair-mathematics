```python
from fractions import Fraction
from itertools import combinations
from math import comb
import sympy as S

def binom(n,k):
    return comb(n,k) if 0 <= k <= n else 0

def endpoints(m,a,w,q):
    s = a+2*m+5-q
    return (tuple(s+w-i for i in range(1,a+1))+tuple(range(2*m+4,3,-2))+(3,2,1),
            tuple(s-i for i in range(1,a+1))+tuple(range(2*m+1,2,-2)))

def det(A):
    A = [r[:] for r in A]
    sign, old = 1, 1
    for i in range(len(A)-1):
        if not A[i][i]:
            p = next((p for p in range(i+1,len(A)) if A[p][i]),None)
            if p is None:
                return 0
            A[p],A[i] = A[i],A[p]
            sign = -sign
        pivot = A[i][i]
        for j in range(i+1,len(A)):
            for h in range(i+1,len(A)):
                A[j][h] = (pivot*A[j][h]-A[j][i]*A[i][h])//old
        old = pivot
    return sign*A[-1][-1]

def path(k,p):
    la,mu = endpoints(*p)
    r = len(la)
    fixed = [[binom(x-y+k-1+j-i,x-y) for j,x in enumerate(la)]
             for i,y in enumerate(mu)]
    free = [[binom(z+x-r+j,x-1) for j,x in enumerate(la)] for z in range(k+3)]
    return sum(det(fixed+[free[z] for z in reversed(Z)])
               for Z in combinations(range(k+3),4))

def ideal(k,p):
    la,mu = endpoints(*p)
    cells = [(i,j) for i,x in enumerate(la)
             for j in range(i+(mu[i] if i<len(mu) else 0),i+x)]
    pos = {c:s for s,c in enumerate(cells)}
    masks = [0]
    for s,(i,j) in enumerate(cells):
        need = sum(1<<pos[c] for c in ((i-1,j),(i,j-1)) if c in pos)
        masks.extend([x | 1<<s for x in masks if x&need == need])
    ix = {x:i for i,x in enumerate(masks)}
    v = [1]+[0]*(len(masks)-1)
    for _ in range(k):
        for s in range(len(cells)):
            bit = 1<<s
            for i,x in enumerate(masks):
                if not x&bit and x|bit in ix:
                    v[ix[x|bit]] += v[i]
    return v[-1]

tests = [(3,2,5,2),(3,2,5,3),(3,5,2,2),(2,3,4,3),
         (1,1,3,3),(1,3,3,3),(1,2,5,3),(1,4,3,3)]
for p in tests:
    v = [path(k,p) for k in range(1,5)]
    assert v == [ideal(k,p) for k in range(1,5)]
    print("path/ideal F(1..4)",p,v)

# The kernel of the derivative of the four-free-start Pfaffian
# with columns (A,B,z,1), assuming A(0)=A(1)=A(2)=0.
z = S.symbols("z")
def C(x,k):
    return S.prod(x-i for i in range(k))/S.factorial(k) if k>=0 else S.S.Zero

def primitive(f):
    v = [f.subs(z,i) for i in range(S.degree(f,z)+1)]
    h = S.S.Zero
    for j in range(len(v)):
        h += v[0]*C(z,j+1)
        v = [y-x for x,y in zip(v,v[1:])]
    return S.expand(h)

def pair0(f,g):
    return sum(f.subs(z,i)*g.subs(z,j)-f.subs(z,j)*g.subs(z,i)
               for i in range(3) for j in range(i))

def kernel(B):
    V = B-pair0(B,S.S.One)*z/4+pair0(B,z)/4
    return S.expand(2*primitive(V)+V-sum(V.subs(z,i) for i in range(3)))

assert S.expand(kernel(C(z,3)-C(z,2))-(2*C(z,4)-C(z,3)))==0
assert S.expand(kernel(C(z+1,5))-(2*C(z+1,6)+C(z+1,5)))==0

u,b = S.symbols("u b")
d = u+b
def evaluate(p,shift):
    return sum((-1)**h*C(u+shift,p-h)*C(u+h,h)/(d+h+1) for h in range(p+1))

# After applying the fixed-minor signs the generic column contributes G;
# the first extra column for m=1,q=3 contributes K. Normalize by 4*b!*u!/d!.
G = (u+1)*(u+2)*(u+3)*(u+3*b+7)/S.prod(d+j for j in range(1,6))
assert S.cancel(evaluate(3,3)-2*evaluate(4,3)-G)==0
a,w = S.symbols("a w")
exc = {u:a+1,b:w+1}
K = S.factor((2*evaluate(6,4)+evaluate(5,4)).subs(exc))
G = G.subs(exc)
kr = (a+5)*(w+2)*(w-a-3)/((a+w+8)*(a+w+9)*(a+3*w+11))
assert S.cancel(K/G-kr)==0

# Extra rectangle columns have negative contributions. Their magnitudes sum to
# T = 4 sum_h W_h (a-h)/(a+2w+h+6) * integral x^d(1-x)^(w+2+h) dx,
# W_h=[v^(h-1)] (2-v)/(1-v)^(w-1). Bound the quotient by its value at h=1,
# extend the positive weight sum to infinity, and integrate with v=1-x.
# The resulting beta integral has integrand x^(a+3)(1-x)^(w+3)(1+x).
ur = ((a-1)*(w+2)*(w+3)*(2*a+w+12) /
      ((a+2*w+7)*(a+w+8)*(a+4)*(a+3*w+11)))
D = (a+w+8)*(a+w+9)*(a+3*w+11)*(a+2*w+7)*(a+4)
ratio = 1+kr-ur
for c in [S.Rational(5,6),S.Rational(4,5),S.Rational(3,4)]:
    N = S.factor(S.cancel(D*(ratio-c)))
    P = S.Poly(N.subs({a:a+1,w:w+3},simultaneous=True),a,w)
    print("bound above",c,"shifted numerator",len(P.terms()),"terms; min coefficient",
          min(P.coeffs()),"constant",P.TC(),"all nonnegative",min(P.coeffs())>=0)
assert all(x>0 for x in S.Poly(S.cancel(D*(ratio-S.Rational(3,4))).subs(
    {a:a+1,w:w+3},simultaneous=True),a,w).coeffs())
print("generic and exceptional kernels and both symbolic reductions verified")
```
