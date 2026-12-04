```python
from itertools import product, combinations
from collections import Counter
from math import gcd
from functools import lru_cache

# Isolate positive roots only. For an open rational interval (l/k,h/k)
# use the coefficients after the Mobius substitution (l+h*z)/(k+k*z).
# Keep endpoints separately; isolate each distinct root to width <= 1.
@lru_cache(maxsize=30000)
def cubic(V,W,X):
    def f(t): return ((V*t+W)*t+X)*t-6
    ts={1}
    def near(l,h,k):
        ts.update(range(max(1,l//k-1),h//k+3))
    if W>=0 or X<=0:
        # Descartes: exactly one positive root.
        lo,hi=0,1
        while f(hi)<0: lo,hi=hi,2*hi
        while hi-lo>1:
            m=(lo+hi)//2
            if f(m)<0: lo=m
            else: hi=m
        near(lo,hi,1)
    else:
        disc=W*W*X*X-4*V*X**3+24*W**3-972*V*V-108*V*W*X
        if disc==0:
            # All repeated roots of this cubic are rational.
            from fractions import Fraction as F
            z=W*W-3*V*X
            root=F(-W,3*V) if not z else F(-54*V-W*X,2*z)
            for x in {root,-F(W,V)-2*root}:
                if x>0: near(x.numerator,x.numerator,x.denominator)
        else:
            h=1
            while min(f(h),(3*V*h+2*W)*h+X,3*V*h+W)<0: h*=2
            if f(h)==0: near(h,h,1)
            stack=[(0,h,1)]
            while stack:
                l,h,k=stack.pop()
                d=h-l
                A=((V*l+W*k)*l+X*k*k)*l-6*k**3
                D=((V*h+W*k)*h+X*k*k)*h-6*k**3
                B=3*A+d*((3*V*l+2*W*k)*l+X*k*k)
                C=3*D-d*((3*V*h+2*W*k)*h+X*k*k)
                signs=[s>0 for s in (A,B,C,D) if s]
                v=sum(i!=j for i,j in zip(signs,signs[1:]))
                if not v: continue
                if v==1 and d<=k:
                    near(l,h,k)
                    continue
                m=l+h
                if ((V*m+W*2*k)*m+X*(2*k)**2)*m==6*(2*k)**3: near(m,m,2*k)
                stack.extend(((2*l,m,2*k),(m,2*h,2*k)))
    vals=[(f(t),t) for t in ts]
    return min(vals),min((p for p in vals if p[0]<0),key=lambda p:p[1],default=None)

pairs=list(combinations(range(4),2))
trip=list(combinations(range(4),3))
idx={p:k for k,p in enumerate(pairs)}
for q,Bmax in ((2,5),(3,5),(4,5),(5,5),(7,5)):
    n=[q**i for i in range(4)]
    m=[q**(i+j-1) for i,j in pairs]
    counts=Counter()
    examples=[]
    for b in product(range(Bmax+1),repeat=4):
        S1,S2,S3=(sum(N*x**d for N,x in zip(n,b)) for d in (1,2,3))
        B=[b[i]+q*b[j] for i,j in pairs]
        # Bound each line weight using all point-in-plane flags.
        cap=[min(b[i],b[j]) for i,j in pairs]
        for i,j,k in trip:
            ij,ik,jk=(idx[p] for p in ((i,j),(i,k),(j,k)))
            cap[ik]=min(cap[ik],b[i]//q)
            cap[jk]=min(cap[jk],b[j]//q,b[k]//q)
        for c in product(*(range(v+1) for v in cap)):
            amin=max(1,*b,*(z-q*x for z,x in zip(B,c)))
            for i,j,k in trip:
                x,y,z=(c[idx[p]] for p in ((i,j),(i,k),(j,k)))
                if x+q*y>b[i] or x+q*z>b[j] or y+q*z>b[k]: break
                amin=max(amin,x+q*y+q*q*z)
            else:
                C1,C2,C3=(sum(N*x**d for N,x in zip(m,c)) for d in (1,2,3))
                BC1=sum(N*z*x for N,z,x in zip(m,B,c))
                BC2=sum(N*z*x*x for N,z,x in zip(m,B,c))
                g=gcd(*b,*c)
                # Search until Q(t,a+s)>=Q(t,a)>=0 for every t>=1,s>=0.
                # The derivative in a is t*[3(a*a-C2)t^2+(3*C1-12a)t+11].
                a=amin
                while True:
                    V=a**3-S3-3*a*C2+3*BC2-2*q*C3
                    W=-6*a*a+3*(S2+C2+a*C1-BC1)
                    X=11*a-2*S1+(2*q-3)*C1
                    if V>0:
                        (val,t),hit=cubic(V,W,X)
                        if gcd(a,g)==1:
                            counts["primitive V>0"]+=1
                            counts["integer hit" if hit else "no integer hit"]+=1
                            if hit:
                                counts["hit at 1" if hit[1]==1 else "first hit later"]+=1
                                if len(examples)<8: examples.append((a,b,c,V,W,X,hit))
                        U=3*(a*a-C2); Z=3*C1-12*a
                        # Also check that all terms of degree >=2 in s
                        # are nonnegative; beyond here no integer can fail.
                        if val>=0 and a>=2 and U>=0 and 2*U+Z>=0 and U+Z+11>=0:
                            counts["certified tails"]+=1
                            break
                    a+=1
    print("q, max b",q,Bmax,dict(counts),"examples",examples,flush=True)
```
