```python
from functools import cache
from math import comb
import sympy as S
from sympy.polys.rings import ring

R,u,v = ring("u,v", S.ZZ)
@cache
def C(i,k):
    return R.one if k in (0,i) else C(i-1,k-1) + u**k*C(i-1,k)

P = {}
for i in range(8):
    for j in range(3):
        h = [R.one] + [R.zero]*max(0,i+j-1)
        for k in range(i+1):
            for l in range(j+1):
                d = i+j-k-l
                if d < 2:
                    continue
                w = C(i,k)*(1+v if (j,l)==(2,1) else 1)
                for e,p in enumerate(P[k,l]):
                    wp = w*p
                    for s in range(1,d):
                        h[e+s] = h[e+s]+wp
        P[i,j] = h

rem = P[7,2][:]
g = []
for k in range(5):
    g.append(rem[k])
    for s in range(9-2*k):
        rem[k+s] = rem[k+s]-comb(8-2*k,s)*g[k]
assert not any(rem)
for k,f in enumerate(g):
    m = min(i for i,j in f)
    print("gamma",k,"u-valuation",m,"leading coefficient in v",
          sum(int(c)*S.Symbol("v")**j for (i,j),c in f.items() if i==m),
          "all coefficients positive",all(c>0 for c in f.values()),flush=True)

t = S.Symbol("t")
for m in (1,2,3,6,12,32):
    q = 2**m
    gs = [sum(S.Rational(int(c),q**i*2**j) for (i,j),c in f.items()) for f in g]
    G = S.Poly.from_list(gs[::-1],t)
    F = G.sqf_part()
    print("n=3, m=",m,"square-free degree, negative root count:",
          F.degree(),F.count_roots(-S.oo,0),flush=True)
    if m==1:
        print("unnormalized gamma coefficients",[2*q**21*c for c in gs],flush=True)

def certificate(f):
    # Clear denominators after u=1/(2+z), v=1/(1+w).
    # Thus z=q-2 >= 0 and w=n-2 >= 0 throughout the matroid family.
    A=max(i for i,j in f)
    B=max(j for i,j in f)
    tmp,out={},{}
    for (i,j),c in f.items():
        for k in range(A-i+1):
            tmp[k,j]=tmp.get((k,j),0)+int(c)*comb(A-i,k)*2**(A-i-k)
    for (k,j),c in tmp.items():
        for l in range(B-j+1):
            out[k,l]=out.get((k,l),0)+c*comb(B-j,l)
    return (A,B),sum(c<0 for c in out.values()),min(c for c in out.values() if c),out[0,0]

# If these three differences are positive, evaluating G at -2*g[k-1]/g[k]
# gives alternating signs and hence four distinct negative roots.
for k in (1,2,3):
    f=g[k]**2-4*g[k-1]*g[k+1]
    print("Kurtz",k,"raw negatives",sum(c<0 for c in f.values()),
          "shifted (bidegree, #negative, least nonzero, constant):",certificate(f),flush=True)

# Alternative certificate: a nonzero discriminant on a connected parameter
# domain preserves the four distinct negative roots at (q,n)=(2,3),
# provided the constant and leading coefficients never vanish.
_,a,b,c,d=g
I=b*b-3*a*c+12*d
J=72*b*d+9*a*b*c-27*c*c-27*a*a*d-2*b**3
D=4*I**3-J**2
print("27*discriminant shifted:",certificate(D),flush=True)
```
