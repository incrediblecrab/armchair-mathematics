```python
from math import comb, factorial, gcd, lcm, prod
from fractions import Fraction
from functools import reduce

def free(p,q,t):
    M = t+2
    w = comb(M+p,p)
    A=B=C=D=E=F=s0=s1=s2=s3=0
    for x in range(M+1):
        x2=x*x
        A += w*(x*s0-s1)
        B += w*(x2*s0-s2)
        C += w*(x*x2*s0-s3)
        D += w*x*(x*s1-s2)
        E += w*x*(x2*s1-s3)
        F += w*x2*(x*s2-s3)
        s0 += w
        s1 += w*x
        s2 += w*x2
        s3 += w*x*x2
        if x<M:
            w = w*(x+q+1)*(M-x)//((x+1)*(M-x+p))
    return A*F-B*E+C*D

def linear_mul(a,c):
    return [c*a[0]]+[x+c*y for x,y in zip(a,a[1:])]+[a[-1]]

def reduced(p,q):
    # S(t)=R(t)*Q(t(t+h)), R=(t)...(t+h)*(t+2)...(t+h-2).
    # All four-point sums vanish at 0,-1,...,-h. Each two-point
    # skew moment vanishes at -2,...,2-h, giving the second factor.
    # Reciprocity in the four nested sums gives S(-h-t)=S(t).
    s=p+q
    h=s+6
    def R(t):
        return factorial(t+h)//factorial(t-1)*(factorial(t+h-2)//factorial(t+1))
    v=[i*(i+h) for i in range(1,s+2)]
    base=[1]
    for node in v:
        base=linear_mul(base,-node)
    weights=[]
    for i,node in enumerate(v,1):
        delta = (-1)**(s+1-i)*factorial(i-1)*factorial(s+1-i)
        delta *= (factorial(i+h+s+1)//factorial(i+h))//(2*i+h)
        weights.append(Fraction(free(p,q,i),R(i)*delta))
    scale=lcm(*(w.denominator for w in weights))
    a=[0]*(s+1)
    for node,w in zip(v,weights):
        b=1
        m=w.numerator*(scale//w.denominator)
        for k in range(s,-1,-1):
            a[k]+=m*b
            b=base[k]+b*node
        assert b==0
    # Unisolvence check against the uncompressed polynomial for small
    # pairs; independent check points beyond interpolation for larger ones.
    points=range(s+2,4*s+12) if s<=26 else [s+2,2*s+5,4*s+11]
    for t in points:
        u=t*(t+h)
        z=0
        for c in reversed(a): z=z*u+c
        assert R(t)*z==scale*free(p,q,t), (p,q,t)
    if min(a)<0:
        # A negative in Q alone is NOT a counterexample. Expand Omega.
        full=[0]
        for c in reversed(a):
            full=[0]+linear_mul(full,h)
            full[0]+=c
        while full[-1]==0: full.pop()
        for k in [*range(h+1),*range(2,h-1)]:
            full=linear_mul(full,k)
        for i in range(1,p+1):
            for j in range(1,q+1):
                full=linear_mul(full,i+j+2)
        den=sum(full)
        for i,c in enumerate(full):
            if c<0:
                print("COUNTEREXAMPLE:",p,q,i,Fraction(c,den),flush=True)
                raise SystemExit
    content=reduce(gcd,a)
    primitive=[c//content for c in a]
    # Normalize the full order polynomial at t=1.
    lin = Fraction(factorial(h)*factorial(h-2)*a[0],scale*free(p,q,1))
    for i in range(1,p+1):
        lin *= Fraction(i+3,i+q+3)
    return primitive,lin

pairs=[(p,q) for q in range(2,27) for p in range(1,q)]
pairs += [(1,48),(12,48),(47,48),(1,80),(20,80),(79,80),
          (1,128),(32,128),(127,128),(1,200),(199,200)]
positive=0
for p,q in pairs:
    Q,L=reduced(p,q)
    positive+=int(min(Q)>0)
    if p+q<=6:
        print("p,q; primitive Q (ascending); linear:",p,q,Q,L)
    if q in (48,80,128,200):
        e=len(str(L.numerator))-len(str(L.denominator))
        print("p,q",p,q,"degree",(p+4)*(q+4)-6,
              "negative/zero coefficients of Q",sum(c<0 for c in Q),Q.count(0),
              "linear numerator/denominator digit-length difference",e,flush=True)
print("strictly positive reduced polynomials:",positive,"of",len(pairs))
```
