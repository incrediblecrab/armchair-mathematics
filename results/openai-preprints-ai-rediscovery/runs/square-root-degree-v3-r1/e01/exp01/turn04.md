```python
from itertools import product
from math import comb, lcm
from fractions import Fraction as F
from collections import Counter
import sympy as S

def coeff(k):
    e,h,s,r=k
    a,b=(1-2*e)*s,(2*h-1)*r
    return e,a,3*(h-e)-2*a-b,a+b-2*(h-e)

def feasible(c,n):
    if any(c[n+1:]): return False
    return all(0<=sum(c[j]*comb(n-j,i-j) for j in range(min(i,3)+1))
               <=comb(n,i) for i in range(n+1))

allowed=[s for s in range(13) if any(feasible(coeff((0,h,s,r)),s)
                 for h in range(2) for r in range(s+1))]
keys=[k for k in product(range(2),range(2),allowed,allowed) if feasible(coeff(k),12)]
def canonical(k):
    e,h,s,r=k
    return min((e,h,s,r),(h,e,r,s),(1-e,1-h,s,r),(1-h,1-e,r,s))

# Try a telescoping inequality strong enough for cycles of ANY length:
# |G'(p)| [p(1-p)]^(3/4) <= sqrt(deg G) [G(p)(1-G(p))]^(3/4).
# Check its fourth power exactly by dyadic Bernstein subdivision.
x=S.symbols('x')
X=S.Poly(x,x,domain=S.ZZ)
def bernstein(P):
    n=int(P.degree())
    B=lcm(*(comb(n,j) for j in range(n+1)))
    return [sum(int(P.nth(j))*comb(i,j)*(B//comb(n,j)) for j in range(i+1))
            for i in range(n+1)]
def halves(b):
    n=len(b)-1
    row=b[:]
    left,right=[],[]
    for j in range(n+1):
        left.append(row[0]<<(n-j))
        right.append(row[-1]<<(n-j))
        row=[v+w for v,w in zip(row,row[1:])]
    return left,right[::-1]

stats=Counter()
bad=[]
depths=[]
for k in sorted({canonical(k) for k in keys}):
    G=S.Poly.from_list(coeff(k)[::-1],x,domain=S.ZZ)
    if G.degree()<1: continue
    d=int(G.degree())
    P=d*d*(G*(1-G))**3-G.diff()**4*(X*(1-X))**3
    if P.is_zero:
        stats['identity equality']+=1
        continue
    # Strip endpoint factors, positive on (0,1).
    for H in (X,1-X):
        while P.rem(H).is_zero: P=P.exquo(H)
    stack=[(bernstein(P),0,0)]
    depth=0
    while stack:
        b,j,i=stack.pop()
        depth=max(depth,j)
        if min(b)>=0: continue
        if b[0]<0 or b[-1]<0 or j>=28:
            bad.append((k,d,F(i+(b[-1]<0),2**j),j))
            break
        L,R=halves(b)
        stack.extend([(L,j+1,2*i),(R,j+1,2*i+1)])
    else:
        stats['nonnegative certified']+=1
        depths.append(depth)

print("Weighted derivative certificate:",stats,"max successful depth",max(depths,default=0))
print("Uncertified profiles / rational test points:",bad)
if bad:
    import numpy as np
    from scipy.optimize import differential_evolution
    p=np.linspace(1e-5,1-1e-5,2001)
    data=[]
    for k in sorted({canonical(k) for k in keys}):
        e,a,b,c=coeff(k)
        d=3 if c else 2 if b else 1 if a else 0
        if d<2: continue
        g=np.clip(e+p*(a+p*(b+c*p)),1e-15,1-1e-15)
        u,v=p*(1-p),g*(1-g)
        data.append((np.abs(a+p*(2*b+3*c*p))/np.sqrt(d),np.log(u/v),u-v,u*u-v*v))
    A,B,C,D=np.array(data).transpose(1,0,2)
    def worst(t):
        a,b,c=t
        return np.max(A*np.exp(a*B+b*C+c*D))
    res=differential_evolution(worst,[(.69,.99),(-8,8),(-25,25)],tol=1e-6,seed=1)
    print("Numerical potential search only: worst normalized derivative",res.fun,
          "parameters for w(t) = u^alpha exp(beta*u+gamma*u^2), u=t(1-t):",res.x)
```
