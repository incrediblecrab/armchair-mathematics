```python
from itertools import product, combinations_with_replacement
from math import comb, isqrt, lcm, prod
from fractions import Fraction as F
from collections import Counter
import random

# Test independently tilted readouts for the UNSWAPPED isometries
# |0> -> cos(A)|00>+sin(A)|11>, |1> -> sin(B)|01>+cos(B)|10>,
# 0 <= A <= B, A+B <= pi/2. Write a=cos(B-A), b=cos(B+A).
# The marginal linear parts are diag(a,b,ab) and diag(c,e,ce),
# c=sqrt(1-b^2), e=sqrt(1-a^2). One marginal has its first two
# squared singular values summing to <=1. It is coordinatewise dominated
# by diag(sqrt(q),sqrt(1-q),sqrt(q(1-q))) for some 1/2<=q<=1:
# take q=max(1/2, first squared singular value of the weaker marginal).
# Thus an upper certificate for EVERY q rejects a decoder tuple for that
# receiver, irrespective of the four independent axes used by the other.
def circle(h):
    return F(h*h-1,h*h+1), F(2*h,h*h+1)

axes = [(F(1),F(0),F(0)), (F(0),F(1),F(0)), (F(0),F(0),F(1))]
for h in (2,4,8,32,128):
    p,b = circle(h)
    for c,s in [(1,0),(-1,0),(0,1),(F(-3,5),F(-4,5))]:
        axes.append((p,b*c,b*s))
D = lcm(*(F(z).denominator for v in axes for z in v))
U = [tuple(int(D*z) for z in v) for v in axes]
assert all(sum(z*z for z in v)==D*D for v in U)
rng = random.Random(26112753)
Q = 1<<34

def classes(m):
    out=[]
    for j in product(*(range(v+1) for v in m)):
        k=tuple(2*i-v for i,v in zip(j,m))
        if k < tuple(-v for v in k):
            continue
        w=prod(comb(v,i) for i,v in zip(j,m))*(2 if any(k) else 1)
        out.append((k,w))
    assert sum(w for k,w in out)==1<<sum(m)
    return out

for m in [(1,1,1,1),(2,1,1,1),(2,2,1,1),(5,1,1,1),
          (2,2,2,2),(7,3,1,1),(13,1,1,1),(31,1,1,1)]:
    n=sum(m)
    beta=F(n*comb(n-1,(n-1)//2),2**(n-1))
    T=int(beta*D*(1<<n))
    assert T==beta*D*(1<<n)
    K=classes(m)
    if n==4:
        tuples=combinations_with_replacement(range(len(U)),4)
    else:
        tuples=sorted({tuple(rng.randrange(len(U)) for _ in m) for _ in range(500)}
                      | {(0,0,i,j) for i in range(len(U)) for j in range(len(U))}
                      | {(0,i,i+1,i+2) for i in range(3,len(U)-2)})
    cnt=Counter()
    maxdepth=0
    for ids in tuples:
        cnt["tuples"]+=1
        vs=[U[g] for g in ids]
        moment=tuple(sum(v*u[i]**2 for v,u in zip(m,vs)) for i in range(3))
        terms=[]
        for k,w in K:
            X,Y,Z=(sum(e*u[i] for e,u in zip(k,vs)) for i in range(3))
            terms.append((X*X,Y*Y,Z*Z,w))
        endpoint=sum(w*isqrt(x) for x,y,z,w in terms)
        assert endpoint<=T
        if endpoint==T and all(x or not(y or z) for x,y,z,w in terms):
            # Each radical is concave in q. Nonnegative left slope at 1
            # certifies that 1 is its SUM's global maximizer.
            slope=sum(F(w*(x-y-z),isqrt(x)) for x,y,z,w in terms if x)
            if slope>=0:
                cnt["endpoint_equality_cert"]+=1
                continue
        stack=[(1,2,2,0)]
        unresolved=False
        while stack:
            l,h,d,dep=stack.pop()
            maxdepth=max(maxdepth,dep)
            coeff=(h*d,(d-l)*d,l*(d-l))
            if (sum(v*j for v,j in zip(coeff,moment))*beta.denominator**2
                <= (d*D*beta.numerator)**2):
                cnt["moment_intervals"]+=1
                continue
            def evalsum(coeff,upper):
                A,B,C=coeff
                s=0
                for x,y,z,w in terms:
                    v=(A*x+B*y+C*z)*Q*Q
                    r=isqrt(v)
                    s+=w*(r+int(upper and r*r!=v))
                return s
            if evalsum(coeff,True)<=d*T*Q:
                cnt["radical_intervals"]+=1
                continue
            j=l+h
            dd=2*d
            if evalsum((j*dd,(dd-j)*dd,j*(dd-j)),False)>dd*T*Q:
                # The dominating ellipsoid itself is realized with B=pi/4,
                # A=pi/4-acos(sqrt(q)); both actual marginals then coincide.
                print("STRICT HIT",m,ids,[axes[i] for i in ids],F(j,dd),flush=True)
                raise SystemExit
            if dep>=42:
                unresolved=True
                break
            stack.extend([(2*l,j,dd,dep+1),(j,2*h,dd,dep+1)])
        cnt["unresolved" if unresolved else "continuum_reject"]+=1
    print(m,"beta",beta,"axes",len(U),"maxdepth",maxdepth,dict(cnt),flush=True)
```
