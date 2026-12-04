```python
from pathlib import Path
from fractions import Fraction as F
from math import gcd, lcm, prod, isqrt
from collections import Counter
import json
from sympy import factorint, primerange

work = Path("/tmp/reciprocal57_1v6yf_bf")
seeds = json.loads((work/"seeds.json").read_text())
primes = list(primerange(5, 110))
qr = {p: {i*i % p for i in range(1,p)} for p in primes}

def fsqrt(x):
    if x < 0:
        return None
    a,b = isqrt(x.numerator),isqrt(x.denominator)
    return F(a,b) if a*a == x.numerator and b*b == x.denominator else None

def add(P,Q,B,C):
    if P is None: return Q
    if Q is None: return P
    x,y=P; w,v=Q
    if x == w:
        if y == -v: return None
        m=(3*x*x-2*(B+C)*x+B*C)/(2*y)
    else:
        m=(v-y)/(w-x)
    t=m*m+B+C-x-w
    return (t,m*(x-t)-y)

def mul(n,P,B,C):
    Q=None
    while n:
        if n&1: Q=add(Q,P,B,C)
        n//=2
        if n: P=add(P,P,B,C)
    return Q

curves=[]
for s,params in seeds:
    for H,D,R in params:
        h,d=F(H,D),F(R,D)
        for flip in range(2):
            # Variable z=u^2 for flip=0, z=1/u^2 for flip=1.
            e=d if flip==0 else -d
            rr=sorted({((i-h-e)/(i-h+e))**2 for i in s})
            assert len(rr)==3
            A=prod(h-e-i for i in s)
            assert A*prod(1-r for r in rr)==(2*d)**6
            b,c=[A*(r-rr[0]) for r in rr[1:]]
            den=lcm(b.denominator,c.denominator)
            g=F(gcd(int(b*den),int(c*den)),den)
            sf=prod(int(p) for p,k in factorint(g.numerator*g.denominator).items() if k%2)
            v=fsqrt(g/sf)
            assert v is not None
            b,c=b/v**2,c/v**2
            assert b.denominator==c.denominator==1
            B,C=int(b),int(c)
            X=A*(1-rr[0])/v**2
            Y=A*(2*d)**3/v**3
            assert Y*Y == X*(X-B)*(X-C)
            T=0
            bounds=[]
            for p in primes:
                if B*C*(B-C)%p==0: continue
                count=1
                for x in range(p):
                    k=x*(x-B)*(x-C)%p
                    count+=1 if k==0 else 2 if k in qr[p] else 0
                T=gcd(T,count)
                bounds.append((p,count))
                if T==4: break
            assert T>=4 and T%4==0
            # E has full rational 2-torsion. T=4 already proves Y!=0 is nontorsion.
            order=0
            if T>4 and mul(T,(X,Y),B,C) is None:
                order=next(n for n in range(2,T+1) if T%n==0 and mul(n,(X,Y),B,C) is None)
            curves.append(dict(s=s,param=[H,D,R],flip=flip,B=B,C=C,T=T,order=order,
                               A=str(A),v=str(v),r0=str(rr[0]),P=[str(X),str(Y)],bounds=bounds))
(work/"curves.json").write_text(json.dumps(curves))
cand=[c for c in curves if c["order"]]
print("quotients:",len(curves),"torsion-bound histogram:",sorted(Counter(c["T"] for c in curves).items()))
print("orders of point above z=1 (0 means proven infinite):",
      sorted(Counter(c["order"] for c in curves).items()))
print("rank-zero candidates:",len(cand),"on shapes:",len({tuple(c["s"]) for c in cand}))
for c in cand:
    print(c["s"],c["param"],"flip",c["flip"],"roots 0,B,C",c["B"],c["C"],
          "T_bound",c["T"],"order",c["order"],"P",c["P"])
print("specified example, both quotients:",
      [(c["B"],c["C"],c["T"],c["order"],c["P"]) for c in curves if c["s"]==[0,1,2,11,17,35]])
```
